module
public import Resonant.ShellInvariant.Phase

@[expose] public noncomputable section
namespace Corner.ShellInvariant
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

open RefBuild NormalODE Outside
variable {O S K : Set (E N)} {Y : E N → Line} {ρ γ δ : Field N} {i j : ℕ}
  {W F : Coeff N} {T : Collar d} {P : Layout d}
variable {C : Collar ((shell N).mean p)} {B : Layout ((shell N).mean p)}

variable {u₀ w₀ : Line}

lemma exponential (hu : ∀ s, HasDerivAt u₀ (a * u₀ s) s) (t : ℝ) :
    u₀ t = Real.exp (a*t) * u₀ 0 := by
  have h : ∀ s, HasDerivAt (fun r => Real.exp (-(a*r)) * u₀ r) 0 s := by
    intro s
    have ht := (((hasDerivAt_id' s).const_mul a).neg.exp).mul (hu s)
    convert ht using 1
    ring
  have he := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  rw [mul_zero,neg_zero,Real.exp_zero,one_mul,Real.exp_neg] at he
  rw [← he,mul_inv_cancel_left₀ (Real.exp_pos _).ne']

lemma no_growing (hu : Modes u₀) (hd : ∀ s, HasDerivAt u₀ (u₀ s) s) : u₀ = 0 := by
  have he (t : ℝ) : u₀ t = Real.exp t * u₀ 0 := by
    simpa only [one_mul] using exponential (u₀ := u₀) (a := 1)
      (fun s => by rw [one_mul]; exact hd s) t
  suffices hz : u₀ 0 = 0 by ext t; simp [he t,hz]
  by_contra h
  obtain ⟨C,hC,hb⟩ := hu.bounded
  have hp := abs_pos.mpr h
  have hi := hb (C / |u₀ 0|) (by positivity)
  rw [he,abs_mul,abs_of_pos (Real.exp_pos _)] at hi
  have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (C / |u₀ 0|)) hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hl
  linarith

lemma helm_zero (hu : Modes u₀) (he : helm u₀ = 0) (hs : deriv u₀ 0 = 0) :
    u₀ = 0 := by
  rw [helm,iteratedDeriv_succ,iteratedDeriv_one,sub_eq_zero] at he
  have hz : deriv u₀ + u₀ = 0 := by
    apply no_growing (hu.der.add hu)
    intro t
    have h := (hu.der.diff t).hasDerivAt.add (hu.diff t).hasDerivAt
    rwa [← he,add_comm (u₀ t)] at h
  have h0 : u₀ 0 = 0 := by simpa [hs] using congrFun hz 0
  have h (t : ℝ) : HasDerivAt u₀ (-1 * u₀ t) t := by
    rw [neg_one_mul,← show deriv u₀ t = -u₀ t from eq_neg_of_add_eq_zero_left (congrFun hz t)]
    exact (hu.diff t).hasDerivAt
  ext t
  simp [exponential h t,h0]

lemma helm_unique (hu : Modes u₀) (hw : Modes w₀)
    (he : helm u₀ = helm w₀) (hs : deriv u₀ 0 = deriv w₀ 0) : u₀ = w₀ := by
  have hd : deriv (u₀-w₀) = deriv u₀ - deriv w₀ :=
    funext fun t => (hu.diff t).hasDerivAt.sub (hw.diff t).hasDerivAt |>.deriv
  apply sub_eq_zero.mp
  apply helm_zero (hu.sub hw)
  · simp only [helm,iteratedDeriv_succ,iteratedDeriv_zero] at he
    rw [helm,iteratedDeriv_succ,iteratedDeriv_one,hd,
      show deriv (deriv u₀ - deriv w₀) = deriv (deriv u₀) - deriv (deriv w₀) from
        funext fun t => (hu.der.diff t).hasDerivAt.sub (hw.der.diff t).hasDerivAt |>.deriv,
      sub_sub_sub_comm,he,sub_self]
  · rw [hd,Pi.sub_apply,hs,sub_self]

end Corner.ShellInvariant
