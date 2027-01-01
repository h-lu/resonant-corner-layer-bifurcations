module
public import Resonant.Cluster.Transport
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
def middle (a : ℝ) := Icc (-a/2) (a/2)
lemma middle_mem : μ ∈ middle a ↔ |μ| ≤ a/2 := by
  rw [middle,mem_Icc,abs_le,neg_div]

structure Selected (β : Weight B) (U : Family N) (h : ℝ) (u : X B)
    (I : Set ℝ) (T : Frame B k) (D : MatrixR k) (a : ℝ) : Prop where
  spectrum : ∃ A : Spectrum β U h, A.base = u ∧ Spans A I T ∧
    ∀ i, A.val i ∉ I → a ≤ |A.val i|
  upper : BddAbove I
  margin : 0 < a
  inv : Invariant β h u T D

lemma Selected.gap (H : Selected β U h u I T D a) : Gap β h u T D 0 a := by
  obtain ⟨A,rfl,hs,hg⟩ := H.spectrum
  apply hs.gap H.inv H.margin
  simpa only [sub_zero] using hg

lemma Selected.count (H : Selected β U h u I T D a) (hc : 0 < c h) :
    WCount B.d U β.field c h I k := by
  obtain ⟨A,_,hs,_⟩ := H.spectrum
  exact hs.count H.upper hc

lemma Gap.select (G : Gap β h u T D 0 a) {T' : Frame B k} {D' : MatrixR k}
    {A' : Spectrum β U t} (E : Transport β h u t A'.base q r)
    (hr : 3/4 ≤ r) (hq : ‖q‖ ≤ a/8) (hd : ‖includeX β‖ * ‖T-T'‖ ≤ 1/8)
    (ho : Ortho β T') (hi : Invariant β t A'.base T' D') (hn : ‖D'‖ ≤ a/2) :
    Selected β U t A'.base (middle a) T' D' (a/2) := by
  have hg (i : ℕ) (hh : A'.val i ∉ middle a) : a/2 < |A'.val i| :=
    lt_of_not_ge (mt middle_mem.mpr hh)
  refine ⟨⟨A',rfl,⟨ho,fun i hh => hi.outside ho (hn.trans_lt (hg i hh)),?_⟩,
    fun i hh => (hg i hh).le⟩,bddAbove_Icc,half_pos G.margin,hi⟩
  intro i hh
  have he := A'.acts i
  rw [← mul_smul_comm] at he
  have hx := hi.remainder A'.setup.pos ho he
  rw [map_smul] at hx
  have hz := G.exclude E hr hq hd (ho.rest_zero _) hx (middle_mem.mp hh)
  rw [rest_apply,sub_eq_zero] at hz
  exact hz.symm

lemma block_small {D' : MatrixR k} (ha : 0 < a) (hr : r ≤ 5/4) (hp : 3/4 ≤ r)
    (hd : ‖D‖ ≤ a/4) (he : ‖D'‖ ≤ a/8) :
    ‖r • (D + D')‖ ≤ a/2 := by
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ r by linarith)]
  refine (mul_le_mul hr ((norm_add_le ..).trans (add_le_add hd he)) (norm_nonneg _)
    (by norm_num)).trans ?_
  linarith


end Corner.Cluster
