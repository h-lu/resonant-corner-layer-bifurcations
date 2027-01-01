module
public import Resonant.Envelope.Swap

@[expose] public noncomputable section
namespace Corner.Envelope
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}


def Estimate {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Plane → Y) (i j : ℕ) :=
  ∃ C > 0, ∀ z x : ℝ, (1+|z|)^j * ‖iteratedFDeriv ℝ i f (z,x)‖ ≤ C

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {a₀ b₀ : Plane → Y}

lemma Estimate.map {Y' : Type} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (ha : Estimate a₀ i j) (hs : ContDiff ℝ ∞ a₀) (L : Y →L[ℝ] Y') :
    Estimate (L ∘ a₀) i j := by
  obtain ⟨C,hC,h⟩ := ha
  refine ⟨‖L‖*C+1,by positivity,fun z x => ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (L.norm_iteratedFDeriv_comp_left (x := (z,x)) (n := i) hs.contDiffAt (by simp))
    (by positivity)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (h z x) (norm_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)

lemma Estimate.add (ha : Estimate a₀ i j) (hb : Estimate b₀ i j)
    (hs : ContDiff ℝ ∞ a₀) (ht : ContDiff ℝ ∞ b₀) :
    Estimate (a₀+b₀) i j := by
  obtain ⟨C,hC,h⟩ := ha
  obtain ⟨D,hD,g⟩ := hb
  refine ⟨C+D,by positivity,fun z x => ?_⟩
  rw [iteratedFDeriv_add_apply (hs.contDiffAt.of_le (by simp)) (ht.contDiffAt.of_le (by simp))]
  exact (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans
    (by rw [mul_add]; exact add_le_add (h z x) (g z x))

end

lemma Pulse.estimate (hf : Pulse F) (i j : ℕ) : Estimate (swap F) i j := by
  induction i generalizing F with
  | zero =>
    simpa only [Estimate,norm_iteratedFDeriv_zero,swap,Real.norm_eq_abs] using hf.bound j
  | succ i ih =>
    have h₁ := (ih hf.deriv).map hf.deriv.reg (insert (ContinuousLinearMap.fst ℝ ℝ ℝ))
    have h₂ := (ih hf.angle).map hf.angle.reg (insert (ContinuousLinearMap.snd ℝ ℝ ℝ))
    have he := h₁.add h₂ ((insert _).contDiff.comp hf.deriv.reg)
      ((insert _).contDiff.comp hf.angle.reg)
    rw [← hf.split] at he
    simpa only [Estimate,norm_iteratedFDeriv_fderiv] using he

theorem Pulse.rapid (hf : Pulse F) : rapidWave (toWave F) :=
  ⟨Complex.ofRealCLM.contDiff.comp hf.reg,fun _ x => by simp only [toWave,hf.2 x],
    fun i j => (hf.estimate i j).map hf.reg Complex.ofRealCLM⟩


end Corner.Envelope
