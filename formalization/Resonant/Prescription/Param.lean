module
public import Resonant.Branches.Taylor
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


lemma invert_level (hf : ContDiffAt ℝ ∞ f 0) (hz : f 0 = 0)
    (hd : HasDerivAt f a 0) (hp : 0 < a) :
    ∃ X : Line, ContDiffAt ℝ ∞ X 0 ∧ X 0 = 0 ∧ deriv X 0 = a⁻¹ ∧
      ∀ᶠ y in 𝓝 (0 : ℝ), f (X y) = y := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have he := hd.hasFDerivAt_equiv hp.ne'
  let X := hf.localInverse he hn
  have hs := hf.hasStrictFDerivAt he hn
  have hs' := hf.to_localInverse he hn
  have hx : X (f 0) = 0 := hs.localInverse_apply_image
  have hi : ∀ᶠ y in 𝓝 (f 0), f (X y) = y := hs.eventually_right_inverse
  have h' : HasStrictDerivAt f a 0 := hf.hasStrictDerivAt hd hn
  have hX : HasDerivAt X a⁻¹ (f 0) := (h'.to_localInverse hp.ne').hasDerivAt
  rw [hz] at hx hi hs' hX
  exact ⟨X,hs',hx,hX.deriv,hi⟩

def onFold (b σ s x : ℝ) := b + σ * Real.sqrt (s^2 + x^2)

lemma fold_jet (hs : 0 < s) (b σ : ℝ) :
    ContDiffAt ℝ ∞ (onFold b σ s) 0 ∧ onFold b σ s 0 = b+σ*s ∧
    HasDerivAt (onFold b σ s) 0 0 ∧ iteratedDeriv 2 (onFold b σ s) 0 = σ / s := by
  have hp (x : ℝ) : 0 < s^2 + x^2 := by positivity
  let g : Line := fun x => Real.sqrt (s^2+x^2)
  have hd (x : ℝ) : HasDerivAt g (x/g x) x := by
    have h := ((((hasDerivAt_id' x).pow 2).const_add (s^2)).sqrt (hp x).ne')
    norm_num at h
    rw [show 2*x/(2*Real.sqrt (s^2+x^2)) = x/g x by unfold g; ring] at h
    exact h
  have he : g 0 = s := by simp [g,Real.sqrt_sq hs.le]
  have hv (x : ℝ) : HasDerivAt (onFold b σ s) (σ * (x/g x)) x :=
    ((hd x).const_mul σ).const_add b
  refine ⟨contDiffAt_const.add (contDiffAt_const.mul ((show ContDiffAt ℝ ∞
    (fun x : ℝ => s^2+x^2) 0 by fun_prop).sqrt (hp _).ne')),?_,?_,?_⟩
  · exact congrArg (fun x => b+σ*x) he
  · simpa using hv 0
  rw [d2,show deriv (onFold b σ s) = fun x => σ*(x/g x) from funext fun x => (hv x).deriv]
  refine ((((hasDerivAt_id' (0:ℝ)).div (hd 0) (he.trans_ne hs.ne')).const_mul σ).deriv).trans ?_
  rw [he]
  field_simp
  ring


theorem parametrize (hs : 0 < s) (hσ : σ = 1 ∨ σ = -1)
    (hr : ContDiffAt ℝ ∞ P.shift (b+σ*s)) (hz : P.shift (b+σ*s) = 0)
    (hc : ContDiffAt ℝ ∞ P.coeff (b+σ*s)) (hp : 0 < P.coeff (b+σ*s)) :
    ∃ T : Line, ContDiffAt ℝ ∞ T 0 ∧ T 0 = b+σ*s ∧ deriv T 0 = 0 ∧
      s * iteratedDeriv 2 T 0 = σ/(4*P.coeff (b+σ*s)) ∧
      ∀ᶠ μ in 𝓝 (0 : ℝ), ∃ X, P.level (T μ) X = μ ∧ X^2 = (T μ - b)^2 - s^2 := by
  let Y := onFold b σ s
  let f : Line := fun x => P.level (Y x) x
  obtain ⟨hy,he,hd,h₂⟩ := fold_jet hs b σ
  change Y 0 = _ at he
  have hr' : ContDiffAt ℝ ∞ P.shift (Y 0) := he.symm ▸ hr
  have hc' : ContDiffAt ℝ ∞ P.coeff (Y 0) := he.symm ▸ hc
  have hp' : 0 < P.coeff (Y 0) := he.symm ▸ hp
  have hf : ContDiffAt ℝ ∞ f 0 :=
    (hr'.comp _ hy).add ((contDiffAt_const.mul ((hc'.sqrt hp'.ne').comp _ hy)).mul contDiffAt_id)
  have hz' : f 0 = 0 := by simp [f,Chart.level,he,hz]
  have hd' : HasDerivAt f (2*Real.sqrt (P.coeff (b+σ*s))) 0 := by
    have h₁ := (hr'.differentiableAt (by simp)).hasDerivAt.comp _ hd
    have h₃ := (((hc'.sqrt hp'.ne').differentiableAt (by simp)).hasDerivAt.comp _ hd).const_mul 2
    simpa only [Function.comp_apply,mul_zero,mul_one,zero_add,he] using!
      h₁.add (h₃.mul (hasDerivAt_id' (0:ℝ)))
  obtain ⟨X,hX,h₀,hX',hi⟩ := invert_level hf hz' hd' (by positivity)
  have hy' : ContDiffAt ℝ ∞ Y (X 0) := by rw [h₀]; exact hy
  refine ⟨Y ∘ X,hy'.comp _ hX,by rw [Function.comp_apply,h₀]; exact he,?_,?_,?_⟩
  · rw [deriv_comp _ (hy'.differentiableAt (by simp)) (hX.differentiableAt (by simp)),
      h₀,hd.deriv,zero_mul]
  · rw [iteratedDeriv_comp_two (hy'.of_le (by simp)) (hX.of_le (by simp)),h₀,hX',h₂,hd.deriv,
      zero_mul,add_zero,inv_pow,mul_pow,Real.sq_sqrt hp.le]
    field_simp
    ring
  filter_upwards [hi] with μ hμ
  refine ⟨X μ,hμ,?_⟩
  have hsq : σ^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [Function.comp_apply,show Y (X μ) = b + σ*Real.sqrt (s^2+(X μ)^2) from rfl,
    add_sub_cancel_left,mul_pow,hsq,Real.sq_sqrt (by positivity)]
  ring

end Corner.Prescription
