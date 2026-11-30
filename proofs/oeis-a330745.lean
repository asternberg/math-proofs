import OMAStatements.S_oeis_a330745

/-!
# An A019505 term which is not highly composite

The 64th A019505 entry has 63360 divisors. The smaller integer
74801040398884800, with signature [6,3,2,2,1,1,1,1,1,1,1,1], has 64512.
Consequently its larger neighbor 97039187544499200 in this comparison
does not set a divisor-count record. This refutes the proposed embedding
after applying the common inverse to primorial deflation. The transition
witnesses use the published data for A019505. Lean checks them against
the registered recurrence. J. Lowell published this counterexample on
November 29, 2021 in the OEIS A019505 entry. Applying the common inverse
of primorial deflation transports that earlier result to A330745.
-/
open OMA.S_oeis_a330745
namespace NonRecord

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step0 : next (1,[]) = (2,[1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step1 : next (2,[1]) = (4,[2]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step2 : next (4,[2]) = (6,[1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step3 : next (6,[1, 1]) = (12,[2, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step4 : next (12,[2, 1]) = (24,[3, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step5 : next (24,[3, 1]) = (48,[4, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step6 : next (48,[4, 1]) = (60,[2, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step7 : next (60,[2, 1, 1]) = (120,[3, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step8 : next (120,[3, 1, 1]) = (240,[4, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step9 : next (240,[4, 1, 1]) = (360,[3, 2, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step10 : next (360,[3, 2, 1]) = (720,[4, 2, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step11 : next (720,[4, 2, 1]) = (1260,[2, 2, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step12 : next (1260,[2, 2, 1, 1]) = (2520,[3, 2, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step13 : next (2520,[3, 2, 1, 1]) = (5040,[4, 2, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step14 : next (5040,[4, 2, 1, 1]) = (10080,[5, 2, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step15 : next (10080,[5, 2, 1, 1]) = (20160,[6, 2, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step16 : next (20160,[6, 2, 1, 1]) = (27720,[3, 2, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step17 : next (27720,[3, 2, 1, 1, 1]) = (55440,[4, 2, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step18 : next (55440,[4, 2, 1, 1, 1]) = (110880,[5, 2, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step19 : next (110880,[5, 2, 1, 1, 1]) = (221760,[6, 2, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step20 : next (221760,[6, 2, 1, 1, 1]) = (332640,[5, 3, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step21 : next (332640,[5, 3, 1, 1, 1]) = (665280,[6, 3, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step22 : next (665280,[6, 3, 1, 1, 1]) = (1081080,[3, 3, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step23 : next (1081080,[3, 3, 1, 1, 1, 1]) = (2162160,[4, 3, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step24 : next (2162160,[4, 3, 1, 1, 1, 1]) = (4324320,[5, 3, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step25 : next (4324320,[5, 3, 1, 1, 1, 1]) = (8648640,[6, 3, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step26 : next (8648640,[6, 3, 1, 1, 1, 1]) = (17297280,[7, 3, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step27 : next (17297280,[7, 3, 1, 1, 1, 1]) = (21621600,[5, 3, 2, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step28 : next (21621600,[5, 3, 2, 1, 1, 1]) = (43243200,[6, 3, 2, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step29 : next (43243200,[6, 3, 2, 1, 1, 1]) = (73513440,[5, 3, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step30 : next (73513440,[5, 3, 1, 1, 1, 1, 1]) = (147026880,[6, 3, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step31 : next (147026880,[6, 3, 1, 1, 1, 1, 1]) = (294053760,[7, 3, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step32 : next (294053760,[7, 3, 1, 1, 1, 1, 1]) = (367567200,[5, 3, 2, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step33 : next (367567200,[5, 3, 2, 1, 1, 1, 1]) = (735134400,[6, 3, 2, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step34 : next (735134400,[6, 3, 2, 1, 1, 1, 1]) = (1396755360,[5, 3, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step35 : next (1396755360,[5, 3, 1, 1, 1, 1, 1, 1]) = (2793510720,[6, 3, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step36 : next (2793510720,[6, 3, 1, 1, 1, 1, 1, 1]) = (5587021440,[7, 3, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step37 : next (5587021440,[7, 3, 1, 1, 1, 1, 1, 1]) = (6983776800,[5, 3, 2, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step38 : next (6983776800,[5, 3, 2, 1, 1, 1, 1, 1]) = (13967553600,[6, 3, 2, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step39 : next (13967553600,[6, 3, 2, 1, 1, 1, 1, 1]) = (27935107200,[7, 3, 2, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step40 : next (27935107200,[7, 3, 2, 1, 1, 1, 1, 1]) = (48886437600,[5, 3, 2, 2, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step41 : next (48886437600,[5, 3, 2, 2, 1, 1, 1, 1]) = (97772875200,[6, 3, 2, 2, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step42 : next (97772875200,[6, 3, 2, 2, 1, 1, 1, 1]) = (160626866400,[5, 3, 2, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step43 : next (160626866400,[5, 3, 2, 1, 1, 1, 1, 1, 1]) = (321253732800,[6, 3, 2, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step44 : next (321253732800,[6, 3, 2, 1, 1, 1, 1, 1, 1]) = (642507465600,[7, 3, 2, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step45 : next (642507465600,[7, 3, 2, 1, 1, 1, 1, 1, 1]) = (1124388064800,[5, 3, 2, 2, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step46 : next (1124388064800,[5, 3, 2, 2, 1, 1, 1, 1, 1]) = (2248776129600,[6, 3, 2, 2, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step47 : next (2248776129600,[6, 3, 2, 2, 1, 1, 1, 1, 1]) = (4497552259200,[7, 3, 2, 2, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step48 : next (4497552259200,[7, 3, 2, 2, 1, 1, 1, 1, 1]) = (8995104518400,[8, 3, 2, 2, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step49 : next (8995104518400,[8, 3, 2, 2, 1, 1, 1, 1, 1]) = (13492656777600,[7, 4, 2, 2, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step50 : next (13492656777600,[7, 4, 2, 2, 1, 1, 1, 1, 1]) = (26985313555200,[8, 4, 2, 2, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step51 : next (26985313555200,[8, 4, 2, 2, 1, 1, 1, 1, 1]) = (48910880818800,[4, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step52 : next (48910880818800,[4, 4, 2, 2, 1, 1, 1, 1, 1, 1]) = (97821761637600,[5, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step53 : next (97821761637600,[5, 4, 2, 2, 1, 1, 1, 1, 1, 1]) = (195643523275200,[6, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step54 : next (195643523275200,[6, 4, 2, 2, 1, 1, 1, 1, 1, 1]) = (391287046550400,[7, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step55 : next (391287046550400,[7, 4, 2, 2, 1, 1, 1, 1, 1, 1]) = (782574093100800,[8, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step56 : next (782574093100800,[8, 4, 2, 2, 1, 1, 1, 1, 1, 1]) = (1516237305382800,[4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step57 : next (1516237305382800,[4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) = (3032474610765600,[5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step58 : next (3032474610765600,[5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) = (6064949221531200,[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step59 : next (6064949221531200,[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) = (12129898443062400,[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step60 : next (12129898443062400,[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) = (24259796886124800,[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step61 : next (24259796886124800,[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) = (48519593772249600,[9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem step62 : next (48519593772249600,[9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) = (97039187544499200,[10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem term63 : a 63 = (97039187544499200, [10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by
  simp only [a, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19, step20, step21, step22, step23, step24, step25, step26, step27, step28, step29, step30, step31, step32, step33, step34, step35, step36, step37, step38, step39, step40, step41, step42, step43, step44, step45, step46, step47, step48, step49, step50, step51, step52, step53, step54, step55, step56, step57, step58, step59, step60, step61, step62]
end NonRecord
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330745.main) := by
  intro h
  have imp := h.2 63 [6,3,2,2,1,1,1,1,1,1,1,1]
  rw [NonRecord.term63] at imp
  have smaller : value [6,3,2,2,1,1,1,1,1,1,1,1] < 97039187544499200 := by decide +kernel
  have bad := imp smaller
  exact (by decide : ¬(tau [6,3,2,2,1,1,1,1,1,1,1,1] < tau [10,4,2,2,1,1,1,1,1,1,1])) bad
