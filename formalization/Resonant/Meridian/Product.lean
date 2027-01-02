module
public import Resonant.Meridian.Algebra
public import Resonant.Inverse.Estimates

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}


lemma projection (L : (ℝ × ℝ) →L[ℝ] ℝ) (hd : ContDiff ℝ ∞ d)
    (hb : ∀ i : ℕ, ∃ C > 0, ∀ z x : ℝ,
      (1+|z|)^j * ‖iteratedFDeriv ℝ i d (L (z,x))‖ ≤ C) :
    Bounds (fun z x => d (L (z,x))) j := by
  intro i
  obtain ⟨C,hC,h⟩ := hb i
  refine ⟨C * ‖L‖^i + 1,by positivity,fun z x => ?_⟩
  change _ * ‖iteratedFDeriv ℝ i (d ∘ L) (z,x)‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hd _ (by simp)]
  refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (by positivity)).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (h z x) (by positivity)).trans (by linarith)

lemma circle_bound (hd : ContDiff ℝ ∞ d) (hp : Function.Periodic d period) :
    Bounds (fun _ x => d x) 0 := by
  apply projection (ContinuousLinearMap.snd ℝ ℝ ℝ) hd
  intro i
  have hk : Function.Periodic (iteratedFDeriv ℝ i d) period := by
    intro x
    rw [← iteratedFDeriv_comp_add_right]
    exact congrArg (fun f => iteratedFDeriv ℝ i f x) (funext hp)
  have hc := hk.compact_of_continuous positive.ne' (hd.continuous_iteratedFDeriv (by simp))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  refine ⟨|B|+1,by positivity,fun z x => ?_⟩
  rw [pow_zero,one_mul]
  exact (hB _ (mem_range_self x)).trans ((le_abs_self _).trans (by linarith))

def axial (F : Line) : Wave := fun z _ => (F z : ℂ)
def angular (d : ℝ → ℂ) : Wave := fun _ x => d x
def tensor (F : Line) (d : ℝ → ℂ) : Wave := axial F * angular d

lemma axial_rapid (hs : ContDiff ℝ ∞ F) (ht : Tail F) : rapidWave (axial F) := by
  have hd := Complex.ofRealCLM.contDiff.comp hs
  refine ⟨hd.comp contDiff_fst,fun _ _ => rfl,fun i j => ?_⟩
  suffices Bounds (axial F) j from this i
  apply projection (ContinuousLinearMap.fst ℝ ℝ ℝ) hd
  intro m
  let P : Line := fun z => (1+|z|)^j
  have hP : PolynomialGrowth P := ⟨1,one_pos,j,fun z => by
    simp [P,abs_of_nonneg (show 0 ≤ (1+|z|)^j by positivity)]⟩
  have hp : Continuous P := by unfold P; fun_prop
  obtain ⟨C,hC,h⟩ := ((ht.exponential m).swap hP).bounded
    (hp.mul (hs.continuous_iteratedDeriv _ (by simp)))
  refine ⟨C,hC,fun z _ => ?_⟩
  change _ * ‖iteratedFDeriv ℝ m (Complex.ofRealLI ∘ F) z‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp),
    norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  simpa only [P,abs_mul,abs_of_nonneg (show 0 ≤ (1+|z|)^j by positivity)] using h z

lemma tensor_rapid (hs : ContDiff ℝ ∞ F) (ht : Tail F)
    (hd : ContDiff ℝ ∞ d) (hp : Function.Periodic d period) :
    rapidWave (tensor F d) := by
  have ha := axial_rapid hs ht
  have hb : ContDiff ℝ ∞ (Function.uncurry (angular d)) := hd.comp contDiff_snd
  exact ⟨ha.1.mul hb,fun z => (ha.2.1 z).mul hp,
    fun i j => (bounds ha j).mul (circle_bound hd hp) ha.1 hb i⟩


end Corner.Meridian
