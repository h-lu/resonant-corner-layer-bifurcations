module
public import Resonant.PulseInput.Flat

@[expose] public noncomputable section
namespace Corner.PulseTrack
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up ParamTrace
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
open PulseInput
variable {Z Z' f₀' g₀' : ι → X B} {γ₀ : ℝ} {flat : Bool}


/-- The ambient family is allowed to depend on the index, including
both endpoints of a control line. All constants refer to the central h. -/
structure Travel (R : Regime ι) (B : Base N) (Y : ι → Family N) (I : ι → ℕ)
    (σ : ι → ℝ) (L γ : ℝ) (Z : ι → X B) : Prop where
  clock : Cost R true σ
  initial : ∀ᶠ i in R.l, Center B (Y i) (R.h i) (I i) L γ (Z i)
  reached : ∀ᶠ i in R.l, At B (Y i) (timeH (R.h i) (σ i))
  size : Cost R false (fun i => potential B (Y i) (R.h i))
  drift : Cost R true (fun i => potential B (Y i) (timeH (R.h i) (σ i)) -
    potential B (Y i) (R.h i))
  small : Cost R true (fun i => level B (Y i) (I i) (R.h i))

namespace Travel
variable (s : Travel R B Y I σ L γ Z)
include s

lemma reduced_small : Cost R true (fun i =>
    reduced B (Y i) (I i) (timeH (R.h i) (σ i))) := by
  have h : Cost R true (fun i =>
      reduced B (Y i) (I i) (timeH (R.h i) (σ i)) -
      reduced B (Y i) (I i) (R.h i)) := by
    refine Cost.of_le s.drift ?_
    filter_upwards [s.initial,s.reached] with i hi hk
    rw [← dist_eq_norm,← dist_eq_norm]
    exact level_dist hk hi.reg (I i)
  have hc : Cost R true (fun i => reduced B (Y i) (I i) (R.h i)) := by
    simpa only [reduced,div_eq_mul_inv] using s.small.mul (inv_sq R)
  simpa only [sub_add_cancel] using h.add hc

lemma level_small : Cost R true (fun i => level B (Y i) (I i) (timeH (R.h i) (σ i))) := by
  simp_rw [level_eq]
  exact s.reduced_small.mul_left
    (from_move (flat_zero s.clock) (mul_time (Isolate.move (flat_zero s.clock))))

lemma margin : ∀ᶠ i in R.l, Margin B (Y i) (timeH (R.h i) (σ i)) (I i) (R.h i ^ L) := by
  have hx := (flat_zero s.clock).rexp.pow 2
  have he := hx.eventually (Ici_mem_nhds (show 7/8 < (Real.exp 0)^2 by norm_num))
  have hd := Isolate.small (hu := s.drift.smul (mul_time R)) L (show (0:ℝ) < 1/8 by norm_num)
  have hl := Isolate.small s.level_small L (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [he,hd,hl,s.initial,s.reached,R.pos] with i h₁ h₂ h₃ hi hk hp
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm] at h₂
  rw [Real.norm_eq_abs,one_div,inv_mul_eq_div] at h₃
  exact ⟨hk,Real.rpow_pos_of_pos hp _,h₃,fun j hj =>
    neighbor_point hi.reg hk (Real.rpow_pos_of_pos hp _) h₁ h₂ (hi.gap j hj)⟩

lemma vector_size : Cost R false Z := by
  have hc : Cost R true (fun i => reduced B (Y i) (I i) (R.h i)) := by
    simpa only [reduced,div_eq_mul_inv] using s.small.mul (inv_sq R)
  exact fixed_cost s.size hc.bounded (s.initial.mono fun _ hi => ⟨hi.mode.fixed,hi.mode.unit⟩)

lemma orth (hf : Cost R flat f₀')
    (ho : ∀ᶠ i in R.l, pair B (Z i) (Z' i) = 0 ∧
      Forced (potential B (Y i) (R.h i)) (Z' i) (f₀' i)) :
    Cost R flat Z' := by
  refine Forced.gain s.size hf ?_ (ho.mono fun _ hi => hi.2)
  apply Cost.of_le (((hf.clm (emb B)).smul (mul_time R)).smul (Cost.power R (-L)))
  filter_upwards [s.initial,ho,R.pos] with i hi h₁ hp
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
    Real.norm_of_nonneg (sq_nonneg _),Real.rpow_neg hp.le,
    le_inv_mul_iff₀ (Real.rpow_pos_of_pos hp _)]
  exact orth_bound hi.reg hi.mode hi.gap (Real.rpow_pos_of_pos hp _) h₁.1 h₁.2

end Travel


end Corner.PulseTrack
