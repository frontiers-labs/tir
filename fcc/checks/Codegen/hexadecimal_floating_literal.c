// RUN: fcc compile --stage ir -o - %s | filecheck %s

float rounded = 0x1.000001p0f;
double exact = 0x1.8p+1;

// CHECK: builtin.global("rounded") : !ptr.p @{{.*}}bytes = [0, 0, 128, 63]{{.*}}align = 4
// CHECK: builtin.global("exact") : !ptr.p @{{.*}}bytes = [0, 0, 0, 0, 0, 0, 8, 64]{{.*}}align = 8
