# S45: recheck the four table conditions (T1)-(T4) of the trap model by brute force,
# independently of Lean.  Run: awk -f check_trap.awk   (expects four lines ending in "failures 0").
BEGIN {
  split("0 2 4 3 5 6 6|3 1 2 3 4 5 6|3 4 2 3 4 5 6|3 3 3 3 3 3 3|3 1 2 3 4 5 6|3 3 6 3 4 5 6|3 3 6 3 5 5 6", R, "|")
  for (i = 0; i < 7; i++) { split(R[i + 1], c, " "); for (j = 0; j < 7; j++) A[i, j] = c[j + 1] }
  n = split("0,0 1,1 1,4 2,2 3,1 3,2 3,3 3,4 3,5 3,6 4,4 5,4 5,5 6,2 6,6", P, " ")
  for (k = 1; k <= n; k++) { split(P[k], p, ","); H[p[1], p[2]] = 1 }

  # (T1) every root S-redex: H(A(A(A(0,x),y),z), A(A(x,z),A(y,z)))
  bad = 0
  for (x = 0; x < 7; x++) for (y = 0; y < 7; y++) for (z = 0; z < 7; z++) {
    l = A[A[A[0, x], y], z]; r = A[A[x, z], A[y, z]]
    if (!((l, r) in H)) bad++
  }
  print "T1 (redex) failures", bad

  # (T2) H(a,b) implies H(A(a,c), A(b,c))
  bad = 0
  for (k = 1; k <= n; k++) { split(P[k], p, ","); for (d = 0; d < 7; d++) if (!((A[p[1], d], A[p[2], d]) in H)) bad++ }
  print "T2 (congruence) failures", bad

  # (T3) Reach = {1,4} is closed under H
  bad = 0
  for (k = 1; k <= n; k++) { split(P[k], p, ","); if ((p[1] == 1 || p[1] == 4) && !(p[2] == 1 || p[2] == 4)) bad++ }
  print "T3 (Reach closed) failures", bad

  # (T4) row 3 is the sink
  bad = 0
  for (d = 0; d < 7; d++) if (A[3, d] != 3) bad++
  print "T4 (sink) failures", bad
}
