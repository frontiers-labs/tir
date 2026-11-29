From Stdlib Require Import Bool Lia List ZArith.
Require Import Primitives Extraction_Types Extraction_FunsExternal Extraction_Funs.
Import ListNotations Primitives.Primitives Extraction_Types.Extraction_Types
  Extraction_FunsExternal.Extraction_FunsExternal Extraction_Funs.Extraction_Funs.
Open Scope Z_scope.
Local Open Scope Primitives_scope.

Lemma usize_bounds (x : usize) : 0 <= to_Z x <= usize_max.
Proof. exact (proj2_sig x). Qed.

Lemma upper_bound_test (x : Z) : x <= usize_max -> scalar_le_max Usize x = true.
Proof.
  intro H. unfold scalar_le_max. apply orb_true_intro. right.
  now apply Z.leb_le.
Qed.

Lemma mk_usize_ok (x : Z) :
  0 <= x <= usize_max -> exists out, mk_scalar Usize x = Ok out /\ to_Z out = x.
Proof.
  intros [Hmin Hmax].
  assert (H : scalar_in_bounds Usize x = true).
  { unfold scalar_in_bounds, scalar_ge_min.
    rewrite upper_bound_test by exact Hmax.
    apply andb_true_intro. split; [apply orb_true_intro; right | reflexivity].
    now apply Z.leb_le. }
  unfold mk_scalar.
  destruct (Sumbool.sumbool_of_bool (scalar_in_bounds Usize x)) as [Yes | No].
  - eexists. split; reflexivity.
  - congruence.
Qed.

Lemma usize_add_ok (x y : usize) :
  to_Z x + to_Z y <= usize_max ->
  exists out, usize_add x y = Ok out /\ to_Z out = to_Z x + to_Z y.
Proof. intro H. apply mk_usize_ok. pose proof (usize_bounds x). pose proof (usize_bounds y). lia. Qed.

Lemma usize_sub_ok (x y : usize) :
  to_Z y <= to_Z x ->
  exists out, usize_sub x y = Ok out /\ to_Z out = to_Z x - to_Z y.
Proof. intro H. apply mk_usize_ok. pose proof (usize_bounds x). pose proof (usize_bounds y). lia. Qed.

Lemma usize_mul_ok (x y : usize) :
  to_Z x * to_Z y <= usize_max ->
  exists out, usize_mul x y = Ok out /\ to_Z out = to_Z x * to_Z y.
Proof. intro H. apply mk_usize_ok. pose proof (usize_bounds x). pose proof (usize_bounds y). nia. Qed.

Lemma usize_rem4_ok (x : usize) :
  exists out, usize_rem x 4%usize = Ok out /\ to_Z out = to_Z x mod 4.
Proof.
  unfold usize_rem, scalar_rem.
  cbn [to_Z proj1_sig]. rewrite andb_false_r.
  change (exists out, mk_scalar Usize (Z.rem (to_Z x) 4) = Ok out /\
    to_Z out = to_Z x mod 4).
  rewrite Z.rem_mod_nonneg by (pose proof (usize_bounds x); lia).
  apply mk_usize_ok. pose proof (Z.mod_pos_bound (to_Z x) 4 ltac:(lia)).
  pose proof usize_max_bound. unfold u32_max in *. lia.
Qed.

Definition pad4 (len : Z) : Z := (4 - len mod 4) mod 4.
Definition string_entry_bytes (len : Z) : Z := 4 + len + pad4 len.
Fixpoint sum_string_entry_bytes (lens : list usize) : Z :=
  match lens with
  | [] => 0
  | len :: rest => string_entry_bytes (to_Z len) + sum_string_entry_bytes rest
  end.

Lemma pad4_range (len : Z) : 0 <= pad4 len < 4.
Proof. apply Z.mod_pos_bound. lia. Qed.

Lemma string_entry_bytes_aligned (len : Z) : string_entry_bytes len mod 4 = 0.
Proof.
  unfold string_entry_bytes, pad4.
  pose proof (Z.div_mod len 4 ltac:(lia)).
  pose proof (Z.div_mod (4 - len mod 4) 4 ltac:(lia)).
  pose proof (Z.div_mod (4 + len + (4 - len mod 4) mod 4) 4 ltac:(lia)).
  pose proof (Z.mod_pos_bound (4 + len + (4 - len mod 4) mod 4) 4 ltac:(lia)). lia.
Qed.

Lemma sum_string_entry_bytes_nonnegative (lens : list usize) : 0 <= sum_string_entry_bytes lens.
Proof.
  induction lens as [|len lens IH]; simpl.
  - lia.
  - pose proof (usize_bounds len). pose proof (pad4_range (to_Z len)).
    unfold string_entry_bytes. lia.
Qed.

Lemma sum_string_entry_bytes_aligned (lens : list usize) : sum_string_entry_bytes lens mod 4 = 0.
Proof.
  induction lens as [|len lens IH]; simpl; [reflexivity|].
  rewrite Z.add_mod by lia. now rewrite string_entry_bytes_aligned, IH.
Qed.

Theorem rust_pad4_spec (len : usize) :
  exists out, tegg_core_pad4 len = Ok out /\ to_Z out = pad4 (to_Z len).
Proof.
  destruct (usize_rem4_ok len) as (a & Ha & E_a).
  pose proof (Z.mod_pos_bound (to_Z len) 4 ltac:(lia)).
  destruct (usize_sub_ok 4%usize a ltac:(change (to_Z a <= 4); lia)) as (b & Hb & E_b).
  destruct (usize_rem4_ok b) as (out & Hout & E_out).
  exists out. unfold tegg_core_pad4, pad4. rewrite Ha. cbn [bind].
  rewrite Hb. cbn [bind]. rewrite Hout. split; [reflexivity|].
  change (to_Z b = 4 - to_Z a) in E_b. now rewrite E_out, E_b, E_a.
Qed.

Theorem rust_string_entry_bytes_aligned (len : usize) :
  string_entry_bytes (to_Z len) <= usize_max ->
  exists out, tegg_core_string_entry_bytes len = Ok out /\
    to_Z out = string_entry_bytes (to_Z len) /\ to_Z out mod 4 = 0.
Proof.
  intro H. destruct (rust_pad4_spec len) as (p & Hp & E_p).
  pose proof (pad4_range (to_Z len)).
  unfold string_entry_bytes in H.
  destruct (usize_add_ok 4%usize len ltac:(change (4 + to_Z len <= usize_max); lia))
    as (a & Ha & E_a).
  change (to_Z a = 4 + to_Z len) in E_a.
  destruct (usize_add_ok a p ltac:(lia)) as (out & Hout & E_out).
  exists out. unfold tegg_core_string_entry_bytes. rewrite Ha. cbn [bind].
  rewrite Hp. cbn [bind]. rewrite Hout. split; [reflexivity|].
  assert (E : to_Z out = string_entry_bytes (to_Z len)) by (unfold string_entry_bytes; lia).
  split; [exact E | rewrite E; apply string_entry_bytes_aligned].
Qed.

Lemma slice_length {T} (s : slice T) :
  to_Z (slice_len s) = Z.of_nat (length (proj1_sig s)).
Proof. destruct s. reflexivity. Qed.

Lemma slice_index_step {T} (s : slice T) (i : usize) :
  to_Z i < Z.of_nat (length (proj1_sig s)) ->
  exists x rest, slice_index_usize s i = Ok x /\
    skipn (Z.to_nat (to_Z i)) (proj1_sig s) = x :: rest /\
    skipn (S (Z.to_nat (to_Z i))) (proj1_sig s) = rest.
Proof.
  intro H. unfold slice_index_usize.
  pose proof (usize_bounds i).
  assert (Hindex : (Z.to_nat (to_Z i) < length (proj1_sig s))%nat) by lia.
  remember (Z.to_nat (to_Z i)) as n in *. remember (proj1_sig s) as xs in *.
  clear -Hindex. revert Hindex. revert n.
  induction xs as [|x xs IH]; intros [|n] Hindex; simpl in *; try lia.
  - exists x, xs. auto.
  - apply IH. lia.
Qed.

Lemma usize_succ_ok {T} (s : slice T) (i : usize) :
  to_Z i < Z.of_nat (length (proj1_sig s)) ->
  exists i', usize_add i 1%usize = Ok i' /\ to_Z i' = to_Z i + 1 /\
    Z.to_nat (to_Z i') = S (Z.to_nat (to_Z i)).
Proof.
  intro H. pose proof (proj2_sig s) as Hbound.
  change (Z.of_nat (length (proj1_sig s)) <= usize_max) in Hbound.
  destruct (usize_add_ok i 1%usize ltac:(change (to_Z i + 1 <= usize_max); lia))
    as (i' & Hi' & E).
  change (to_Z i' = to_Z i + 1) in E.
  exists i'. split; [exact Hi'|]. split; [exact E|].
  pose proof (usize_bounds i). rewrite E, Z2Nat.inj_add by lia. lia.
Qed.

Lemma rust_sum_string_loop (lens : slice usize) (n : nat) (total i : usize) :
  (length (proj1_sig lens) - Z.to_nat (to_Z i) < n)%nat ->
  to_Z total + sum_string_entry_bytes (skipn (Z.to_nat (to_Z i)) (proj1_sig lens)) <= usize_max ->
  exists out, tegg_core_sum_string_entry_bytes_loop n lens total i = Ok out /\
    to_Z out = to_Z total + sum_string_entry_bytes (skipn (Z.to_nat (to_Z i)) (proj1_sig lens)).
Proof.
  revert total i. induction n as [|n IH]; intros total i Hfuel Hbound; [lia|].
  cbn [tegg_core_sum_string_entry_bytes_loop].
  unfold scalar_ltb. rewrite slice_length.
  pose proof (usize_bounds i).
  destruct (to_Z i <? Z.of_nat (length (proj1_sig lens))) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    destruct (slice_index_step lens i Hlt) as (len & rest & Hget & Hdrop & Hrest).
    rewrite Hget. cbn [bind]. rewrite Hdrop in Hbound. cbn [sum_string_entry_bytes] in Hbound.
    pose proof (sum_string_entry_bytes_nonnegative rest).
    pose proof (usize_bounds total).
    destruct (rust_string_entry_bytes_aligned len ltac:(lia)) as (bytes & Hbytes & Ebytes & _).
    rewrite Hbytes. cbn [bind].
    destruct (usize_add_ok total bytes ltac:(lia)) as (total' & Htotal' & Etotal').
    rewrite Htotal'. cbn [bind].
    destruct (usize_succ_ok lens i Hlt) as (i' & Hi' & Ei' & Ni').
    rewrite Hi'. cbn [bind].
    destruct (IH total' i') as (out & Hout & Eout).
    + rewrite Ni'. lia.
    + rewrite Ni', Hrest. lia.
    + exists out. rewrite Hdrop, Ni', Hrest in *. simpl in *. split; [exact Hout|lia].
  - apply Z.ltb_ge in Hlt.
    rewrite skipn_all2 by lia. simpl. exists total. split; [reflexivity|lia].
Qed.

Theorem rust_sum_string_entry_bytes_spec (lens : slice usize) (n : nat) :
  (length (proj1_sig lens) < n)%nat ->
  sum_string_entry_bytes (proj1_sig lens) <= usize_max ->
  exists out, tegg_core_sum_string_entry_bytes n lens = Ok out /\
    to_Z out = sum_string_entry_bytes (proj1_sig lens) /\ to_Z out mod 4 = 0.
Proof.
  intros Hfuel Hbound. unfold tegg_core_sum_string_entry_bytes.
  destruct (rust_sum_string_loop lens n 0%usize 0%usize) as (out & Hout & E).
  - cbn. lia.
  - change (0 + sum_string_entry_bytes (proj1_sig lens) <= usize_max). lia.
  - exists out. change (to_Z out = 0 + sum_string_entry_bytes (proj1_sig lens)) in E.
    split; [exact Hout|]. split; [lia|].
    rewrite E. apply sum_string_entry_bytes_aligned.
Qed.

Theorem rust_tegg_file_bytes_aligned (lens : slice usize) (n : nat) (words : usize) :
  (length (proj1_sig lens) < n)%nat ->
  12 + sum_string_entry_bytes (proj1_sig lens) + 4 * to_Z words <= usize_max ->
  exists out, tegg_core_tegg_file_bytes n lens words = Ok out /\
    to_Z out = 12 + sum_string_entry_bytes (proj1_sig lens) + 4 * to_Z words /\ to_Z out mod 4 = 0.
Proof.
  intros Hfuel Hbound. unfold tegg_core_tegg_file_bytes.
  pose proof (usize_bounds words).
  pose proof (sum_string_entry_bytes_nonnegative (proj1_sig lens)).
  destruct (rust_sum_string_entry_bytes_spec lens n Hfuel ltac:(lia)) as (total & Htotal & Et & Hmod).
  destruct (usize_add_ok 12%usize total ltac:(change (12 + to_Z total <= usize_max); lia))
    as (head & Hhead & Eh).
  destruct (usize_mul_ok 4%usize words ltac:(change (4 * to_Z words <= usize_max); lia))
    as (body & Hbody & Eb).
  change (to_Z head = 12 + to_Z total) in Eh.
  change (to_Z body = 4 * to_Z words) in Eb.
  destruct (usize_add_ok head body ltac:(lia)) as (out & Hout & Eout).
  exists out. rewrite Htotal. cbn [bind]. rewrite Hhead. cbn [bind]. rewrite Hbody.
  cbn [bind]. split; [exact Hout|]. split; [lia|].
  pose proof (Z.div_mod (to_Z total) 4 ltac:(lia)).
  pose proof (Z.div_mod (to_Z out) 4 ltac:(lia)).
  pose proof (Z.mod_pos_bound (to_Z out) 4 ltac:(lia)). lia.
Qed.

Lemma vec_push_ok {T} (v : alloc_vec_Vec T) (x : T) :
  Z.of_nat (length (proj1_sig v)) + 1 <= usize_max ->
  exists out, alloc_vec_Vec_push v x = Ok out /\ proj1_sig out = proj1_sig v ++ [x].
Proof.
  intro H. unfold alloc_vec_Vec_push, alloc_vec_Vec_bind, alloc_vec_Vec_to_list.
  cbn [bind].
  assert (Htest : scalar_le_max Usize (Z.of_nat (length (proj1_sig v ++ [x]))) = true).
  { apply upper_bound_test. rewrite length_app. simpl. lia. }
  destruct (Sumbool.sumbool_of_bool (scalar_le_max Usize (Z.of_nat (length (proj1_sig v ++ [x])))))
    as [Yes | No].
  - eexists. split; reflexivity.
  - congruence.
Qed.

Fixpoint check_binds (w : Z) (binds : list tegg_core_Bind_t) : option Z :=
  match binds with
  | [] => Some w
  | Tegg_core_Bind_New r :: rest =>
      if to_Z r =? w then check_binds (w + 1) rest else None
  | Tegg_core_Bind_Same r :: rest =>
      if to_Z r <? w then check_binds w rest else None
  end.

Fixpoint valid_reqs (w : Z) (reqs : list tegg_core_ColReq_t) : Prop :=
  match reqs with
  | [] => True
  | Tegg_core_ColReq_Fresh :: rest => valid_reqs (w + 1) rest
  | Tegg_core_ColReq_Known r :: rest => to_Z r < w /\ valid_reqs w rest
  end.

Theorem valid_reqs_of_all_lt (w : Z) (reqs : list tegg_core_ColReq_t) :
  (forall r, In (Tegg_core_ColReq_Known r) reqs -> to_Z r < w) ->
  valid_reqs w reqs.
Proof.
  revert w. induction reqs as [|[|r] rest IH]; simpl; intros w H; auto.
  - apply IH. intros r Hr. specialize (H r (or_intror Hr)). lia.
Qed.

Lemma check_binds_append (w w' : Z) (prefix suffix : list tegg_core_Bind_t) :
  check_binds w prefix = Some w' ->
  check_binds w (prefix ++ suffix) = check_binds w' suffix.
Proof.
  revert w. induction prefix as [|[r|r] prefix IH]; simpl; intros w H.
  - now inversion H.
  - destruct (to_Z r =? w); [now apply IH|discriminate].
  - destruct (to_Z r <? w); [now apply IH|discriminate].
Qed.

Inductive binds_requests : Z -> list tegg_core_ColReq_t -> list tegg_core_Bind_t -> Z -> Prop :=
| binds_done w : binds_requests w [] [] w
| binds_fresh w reg reqs binds final :
    to_Z reg = w -> binds_requests (w + 1) reqs binds final ->
    binds_requests w (Tegg_core_ColReq_Fresh :: reqs) (Tegg_core_Bind_New reg :: binds) final
| binds_known w reg reqs binds final :
    binds_requests w reqs binds final ->
    binds_requests w (Tegg_core_ColReq_Known reg :: reqs) (Tegg_core_Bind_Same reg :: binds) final.

Lemma rust_alloc_binds_loop (reqs : slice tegg_core_ColReq_t) (n : nat) (initial : Z)
  (w : usize) (binds : alloc_vec_Vec tegg_core_Bind_t) (i : usize) :
  (length (proj1_sig reqs) - Z.to_nat (to_Z i) < n)%nat ->
  initial + Z.of_nat (length (proj1_sig reqs)) <= usize_max ->
  Z.of_nat (length (proj1_sig binds)) = to_Z i ->
  to_Z w <= initial + to_Z i ->
  check_binds initial (proj1_sig binds) = Some (to_Z w) ->
  valid_reqs (to_Z w) (skipn (Z.to_nat (to_Z i)) (proj1_sig reqs)) ->
  exists out w', tegg_core_alloc_binds_loop n w reqs binds i = Ok (out, w') /\
    check_binds initial (proj1_sig out) = Some (to_Z w') /\
    exists suffix, proj1_sig out = proj1_sig binds ++ suffix /\
      binds_requests (to_Z w) (skipn (Z.to_nat (to_Z i)) (proj1_sig reqs)) suffix (to_Z w').
Proof.
  revert w binds i. induction n as [|n IH]; intros w binds i Hfuel Hbound Hlen Hw Hcheck Hvalid; [lia|].
  cbn [tegg_core_alloc_binds_loop]. unfold scalar_ltb. rewrite slice_length.
  pose proof (usize_bounds i).
  destruct (to_Z i <? Z.of_nat (length (proj1_sig reqs))) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    destruct (slice_index_step reqs i Hlt) as (req & rest & Hget & Hdrop & Hrest).
    destruct (usize_succ_ok reqs i Hlt) as (i' & Hi' & Ei' & Ni').
    pose proof (proj2_sig reqs) as Hreqs.
    change (Z.of_nat (length (proj1_sig reqs)) <= usize_max) in Hreqs.
    rewrite Hget. cbn [bind]. rewrite Hdrop in Hvalid.
    destruct req as [|r].
    + cbn [valid_reqs] in Hvalid.
      destruct (vec_push_ok binds (Tegg_core_Bind_New w) ltac:(lia)) as (binds' & Hpush & Epush).
      destruct (usize_add_ok w 1%usize ltac:(change (to_Z w + 1 <= usize_max); lia)) as (w' & Hw' & Ew').
      change (to_Z w' = to_Z w + 1) in Ew'.
      rewrite Hpush. cbn [bind]. rewrite Hw'. cbn [bind]. rewrite Hi'. cbn [bind].
      destruct (IH w' binds' i' ltac:(rewrite Ni'; lia) Hbound
        ltac:(rewrite Epush, length_app; simpl; lia) ltac:(lia)
        ltac:(rewrite Epush, (check_binds_append _ _ _ _ Hcheck); simpl; rewrite Z.eqb_refl; now rewrite Ew')
        ltac:(now rewrite Ew', Ni', Hrest))
        as (out & final & Hrun & Hlegal & suffix & Hout & Halloc).
      exists out, final. split; [exact Hrun |]. split; [exact Hlegal |].
      exists (Tegg_core_Bind_New w :: suffix). split.
      * now rewrite Hout, Epush, <- app_assoc.
      * rewrite Hdrop. constructor; [reflexivity |].
        now rewrite Ew', Ni', Hrest in Halloc.
    + cbn [valid_reqs] in Hvalid. destruct Hvalid as [Hr Hvalid].
      destruct (vec_push_ok binds (Tegg_core_Bind_Same r) ltac:(lia)) as (binds' & Hpush & Epush).
      rewrite Hpush. cbn [bind]. rewrite Hi'. cbn [bind].
      destruct (IH w binds' i' ltac:(rewrite Ni'; lia) Hbound
        ltac:(rewrite Epush, length_app; simpl; lia) ltac:(lia)
        ltac:(rewrite Epush, (check_binds_append _ _ _ _ Hcheck); simpl; now rewrite (proj2 (Z.ltb_lt _ _) Hr))
        ltac:(now rewrite Ni', Hrest))
        as (out & final & Hrun & Hlegal & suffix & Hout & Halloc).
      exists out, final. split; [exact Hrun |]. split; [exact Hlegal |].
      exists (Tegg_core_Bind_Same r :: suffix). split.
      * now rewrite Hout, Epush, <- app_assoc.
      * rewrite Hdrop. constructor. now rewrite Ni', Hrest in Halloc.
  - exists binds, w. split; [reflexivity |]. split; [exact Hcheck |].
    exists []. split; [now rewrite app_nil_r |].
    rewrite skipn_all2; [constructor |]. apply Z.ltb_ge in Hlt. lia.
Qed.

Theorem rust_alloc_binds_valid (w : usize) (reqs : slice tegg_core_ColReq_t) (n : nat) :
  (length (proj1_sig reqs) < n)%nat ->
  to_Z w + Z.of_nat (length (proj1_sig reqs)) <= usize_max ->
  valid_reqs (to_Z w) (proj1_sig reqs) ->
  exists out w', tegg_core_alloc_binds n w reqs = Ok (out, w') /\
    check_binds (to_Z w) (proj1_sig out) = Some (to_Z w') /\
    binds_requests (to_Z w) (proj1_sig reqs) (proj1_sig out) (to_Z w').
Proof.
  intros Hfuel Hbound Hvalid. unfold tegg_core_alloc_binds.
  destruct (rust_alloc_binds_loop reqs n (to_Z w) w (alloc_vec_Vec_new _) 0%usize
    ltac:(cbn; lia) Hbound eq_refl ltac:(cbn; lia) eq_refl Hvalid)
    as (out & final & Hrun & Hlegal & suffix & Hout & Halloc).
  exists out, final. split; [exact Hrun |]. split; [exact Hlegal |].
  rewrite Hout. exact Halloc.
Qed.

Definition valid_child_order {T} (nodes : list (tegg_core_VmNode_t T)) : Prop :=
  forall i node, nth_error nodes i = Some node ->
    forall c, In c (proj1_sig (tegg_core_VmNode_children node)) -> to_Z c < Z.of_nat i.

Lemma valid_child_order_append {T} (nodes : list (tegg_core_VmNode_t T)) (node : tegg_core_VmNode_t T) :
  valid_child_order nodes ->
  (forall c, In c (proj1_sig (tegg_core_VmNode_children node)) -> to_Z c < Z.of_nat (length nodes)) ->
  valid_child_order (nodes ++ [node]).
Proof.
  intros Hvalid Hnode i got Hget c Hc.
  destruct (Nat.lt_ge_cases i (length nodes)) as [Hi | Hi].
  - rewrite nth_error_app1 in Hget by exact Hi. exact (Hvalid i got Hget c Hc).
  - rewrite nth_error_app2 in Hget by exact Hi.
    destruct (i - length nodes)%nat as [|j] eqn:E; simpl in Hget.
    + inversion Hget; subst. replace i with (length nodes) by lia. now apply Hnode.
    + destruct j; discriminate.
Qed.

Lemma rust_push_parent_node_valid {T} (nodes : alloc_vec_Vec (tegg_core_VmNode_t T)) (child : usize) (step : T) :
  Z.of_nat (length (proj1_sig nodes)) + 1 <= usize_max ->
  valid_child_order (proj1_sig nodes) ->
  to_Z child < Z.of_nat (length (proj1_sig nodes)) ->
  exists parent out children, tegg_core_push_parent_node nodes child step = Ok (parent, out) /\
    length (proj1_sig out) = S (length (proj1_sig nodes)) /\
    to_Z parent = Z.of_nat (length (proj1_sig nodes)) /\ valid_child_order (proj1_sig out) /\
    proj1_sig out = proj1_sig nodes ++ [mktegg_core_VmNode_t step children] /\
    proj1_sig children = [child].
Proof.
  intros Hbound Hvalid Hchild. unfold tegg_core_push_parent_node.
  destruct (vec_push_ok (alloc_vec_Vec_new usize) child ltac:(cbn; pose proof usize_max_bound; unfold u32_max in *; lia))
    as (children & Hchildren & Echildren).
  destruct (vec_push_ok nodes (mktegg_core_VmNode_t step children) Hbound) as (out & Hout & Eout).
  exists (alloc_vec_Vec_len nodes), out, children.
  rewrite Hchildren. cbn [bind]. rewrite Hout. split; [reflexivity|].
  split; [rewrite Eout, length_app; simpl; lia|]. split; [reflexivity|].
  split; [|now split].
  rewrite Eout. apply valid_child_order_append; [exact Hvalid|].
  cbn. rewrite Echildren. cbn. intros c [E | F]; [now subst|contradiction].
Qed.

Definition vm_node_contents {T} (node : tegg_core_VmNode_t T) : T * list Z :=
  (tegg_core_VmNode_payload node, map to_Z (proj1_sig (tegg_core_VmNode_children node))).

Fixpoint parent_chain {T} (next : nat) (child : Z) (steps : list T) : list (T * list Z) :=
  match steps with
  | [] => []
  | step :: rest => (step, [child]) :: parent_chain (S next) (Z.of_nat next) rest
  end.

Lemma slice_reverse_contents {T} (steps : slice T) :
  proj1_sig (core_slice_Slice_reverse steps) = rev (proj1_sig steps).
Proof. destruct steps. reflexivity. Qed.

Lemma rust_build_chain_loop {T} (n : nat) (steps : alloc_vec_Vec T)
  (nodes : alloc_vec_Vec (tegg_core_VmNode_t T)) (child : usize) :
  (length (proj1_sig steps) < n)%nat ->
  Z.of_nat (length (proj1_sig nodes) + length (proj1_sig steps)) <= usize_max ->
  valid_child_order (proj1_sig nodes) ->
  to_Z child < Z.of_nat (length (proj1_sig nodes)) ->
  exists out root suffix, tegg_core_build_chain_aux_loop n steps nodes child = Ok (out, root) /\
    valid_child_order (proj1_sig out) /\ to_Z root < Z.of_nat (length (proj1_sig out)) /\
    proj1_sig out = proj1_sig nodes ++ suffix /\
    map vm_node_contents suffix =
      parent_chain (length (proj1_sig nodes)) (to_Z child) (rev (proj1_sig steps)) /\
    to_Z root = match rev (proj1_sig steps) with
      | [] => to_Z child
      | _ :: rest => Z.of_nat (length (proj1_sig nodes) + length rest)
      end.
Proof.
  revert steps nodes child. induction n as [|n IH]; intros steps nodes child Hfuel Hbound Hvalid Hchild; [lia|].
  cbn [tegg_core_build_chain_aux_loop alloc_vec_Vec_pop bind].
  destruct (rev (proj1_sig steps)) as [|step rest] eqn:E.
  - exists nodes, child, []. cbn [hd_error parent_chain map]. now rewrite app_nil_r.
  - cbn [hd_error].
    assert (Elen : length (proj1_sig steps) = S (length rest)).
    { rewrite <- (length_rev (proj1_sig steps)), E. reflexivity. }
    assert (Etail : rev (proj1_sig (vec_pop_tail steps)) = rest).
    { change (rev (rev (tl (rev (proj1_sig steps)))) = rest).
      now rewrite rev_involutive, E. }
    assert (Ltail : length (proj1_sig (vec_pop_tail steps)) = length rest).
    { now rewrite <- length_rev, Etail. }
    destruct (rust_push_parent_node_valid nodes child step ltac:(lia) Hvalid Hchild)
      as (parent & nodes' & children & Hparent & Lnodes & Eparent & Hvalid' & Enodes & Echildren).
    rewrite Hparent. cbn [bind].
    destruct (IH (vec_pop_tail steps) nodes' parent ltac:(lia) ltac:(lia) Hvalid' ltac:(lia))
      as (out & root & suffix & Hrun & Horder & Hroot & Eout & Esuffix & Eroot).
    exists out, root, (mktegg_core_VmNode_t step children :: suffix).
    repeat split; try assumption.
    + rewrite Eout, Enodes. now rewrite <- app_assoc.
    + cbn [map parent_chain]. unfold vm_node_contents at 1. simpl.
      now rewrite Echildren, Esuffix, Lnodes, Eparent, Etail.
    + rewrite Etail, Lnodes, Eparent in Eroot.
      destruct rest; simpl in *; lia.
Qed.

Theorem rust_build_chain_valid {T} (nodes : alloc_vec_Vec (tegg_core_VmNode_t T))
  (leaf : T) (parents : alloc_vec_Vec T) (n : nat) :
  (length (proj1_sig parents) < n)%nat ->
  Z.of_nat (length (proj1_sig nodes) + 1 + length (proj1_sig parents)) <= usize_max ->
  valid_child_order (proj1_sig nodes) ->
  exists out root suffix, tegg_core_build_chain n nodes leaf parents = Ok (out, root) /\
    valid_child_order (proj1_sig out) /\ to_Z root < Z.of_nat (length (proj1_sig out)) /\
    proj1_sig out = proj1_sig nodes ++ suffix /\
    map vm_node_contents suffix = (leaf, []) ::
      parent_chain (S (length (proj1_sig nodes))) (Z.of_nat (length (proj1_sig nodes))) (proj1_sig parents) /\
    to_Z root = Z.of_nat (length (proj1_sig nodes) + length (proj1_sig parents)).
Proof.
  intros Hfuel Hbound Hvalid.
  unfold tegg_core_build_chain, tegg_core_build_chain_aux, alloc_vec_Vec_deref_mut.
  destruct (vec_push_ok nodes
    (mktegg_core_VmNode_t leaf (alloc_vec_Vec_new usize)) ltac:(lia)) as (nodes' & Hnodes & Enodes).
  rewrite Hnodes. cbn [bind].
  assert (Lnodes : length (proj1_sig nodes') = S (length (proj1_sig nodes))).
  { rewrite Enodes, length_app. simpl. lia. }
  assert (Hvalid' : valid_child_order (proj1_sig nodes')).
  { rewrite Enodes. apply valid_child_order_append. exact Hvalid. simpl. contradiction. }
  assert (Hchild : to_Z (alloc_vec_Vec_len nodes) < Z.of_nat (length (proj1_sig nodes'))).
  { change (Z.of_nat (length (proj1_sig nodes)) < Z.of_nat (length (proj1_sig nodes'))). lia. }
  lazymatch goal with
  | |- context [tegg_core_build_chain_aux_loop n ?steps nodes' (alloc_vec_Vec_len nodes)] =>
      destruct (rust_build_chain_loop n steps nodes' (alloc_vec_Vec_len nodes))
        as (out & root & suffix & Hrun & Horder & Hroot & Eout & Esuffix & Eroot)
  end.
  - rewrite ?slice_reverse_contents, ?length_rev. exact Hfuel.
  - rewrite ?slice_reverse_contents, ?length_rev. lia.
  - exact Hvalid'.
  - exact Hchild.
  - exists out, root, (mktegg_core_VmNode_t leaf (alloc_vec_Vec_new usize) :: suffix).
    repeat split; try assumption.
    + rewrite Eout, Enodes. now rewrite <- app_assoc.
    + cbn [map]. rewrite Esuffix, Lnodes, ?slice_reverse_contents, ?rev_involutive.
      reflexivity.
    + rewrite Lnodes, slice_reverse_contents, rev_involutive in Eroot.
      change (to_Z (alloc_vec_Vec_len nodes)) with (Z.of_nat (length (proj1_sig nodes))) in Eroot.
      destruct (proj1_sig parents); simpl in *; lia.
Qed.
