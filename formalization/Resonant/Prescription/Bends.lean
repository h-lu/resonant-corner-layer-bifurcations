module
public import Resonant.Prescription.Apart
public import Resonant.Prescription.Param

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


variable {F : ℝ → ℂ → ℂ}

lemma fold_of_two (hf : TwoFolds d H r m χ.u) (ht : |t| ≤ r) (hz : m t = 0) :
    Fold d (timeH H t) (χ.u t 0) := by
  obtain ⟨l,u,⟨_,_,_,_,_,_,_,hi,ho⟩,hl,hu⟩ := hf
  rcases lt_trichotomy t l with h|rfl|h
  · exact ((ho t ht (.inl h)).ne hz).elim
  · exact hl
  rcases lt_trichotomy t u with h'|rfl|h'
  · exact ((hi _ ⟨h,h'⟩).ne' hz).elim
  · exact hu
  exact ((ho t ht (.inr h')).ne hz).elim

lemma Scale.bends (h : Scale χ r a c η δ ε) (hp : 0 < η)
    (hb : Branches d D B M θ H r n χ.m χ.u) : TwoFolds d H r χ.m χ.u := by
  have ht := h.schedule.center_lt.le
  have hm : 0 < χ.m (c*δ) := by
    rw [← neg_neg (χ.m _),h.square ht,neg_pos,rad,sub_self,zero_pow (by decide : 2 ≠ 0),
      zero_sub]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (h.mpos ht))
      (neg_lt_zero.mpr (mul_pos hp (sq_pos_of_pos h.schedule.pos)))
  obtain ⟨b,_,hh,_,_,hf⟩ := hb.2.2.2.2
  apply hf
  by_cases he : c*δ = b
  · rwa [← he]
  exact hm.trans (hh _ ht he)

theorem Scale.curvature (h : Scale χ r a c η δ ε) (hp : 0 < η)
    (hr : ∀ t : ℝ, |t| ≤ r → Readout χ F R t)
    (hb : Branches d D B M θ H r n χ.m χ.u) :
    Curvature d (chart χ F R c η δ) H (c*δ) (δ*Real.sqrt η) := by
  rw [show δ*Real.sqrt η = width δ η by rw [width,max_eq_left hp.le]]
  intro σ hσ
  have ht := (h.schedule.inside (t := σ) (by rcases hσ with rfl | rfl <;>
    norm_num [Set.mem_Icc])).le
  have hz : χ.m (c*δ+σ*width δ η) = 0 := by
    have hsq : σ^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [← neg_eq_zero,h.square ht,rad,add_sub_cancel_left,mul_pow,hsq,one_mul,
      width_sq hp.le,sub_self,mul_zero]
  refine ⟨?_,parametrize (h.schedule.width_pos hp) hσ (hr _ ht).mid_reg
    ((hr _ ht).vanishes hz) (h.fact.smooth _ ht) (h.pos ht)⟩
  simp only [chart,mul_zero]
  exact fold_of_two (h.bends hp hb) ht hz

end Corner.Prescription
