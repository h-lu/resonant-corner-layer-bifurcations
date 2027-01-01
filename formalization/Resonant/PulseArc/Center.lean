module
public import Resonant.PulseChart.Real
public import Resonant.Branches.Window

@[expose] public noncomputable section
namespace Corner.PulseArc
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
variable {κ β θ q P Q : ℝ} {hh : Down p.H}
open Corner.Separation
open Pulse
variable {r₂ r₃ : Controls} {Ξ' : ℕ → Controls → ScalarChart N}
open Turning
variable {g₁ y₁ c₁ f₁ h₁ : ℕ → Controls → Line} {η ξ δ : ℝ}

structure FlatStart (H : ℕ → ℝ) (f : ℕ → Controls → Line) : Prop where
  value : Control.Rapid H (fun i r => f i r 0)
  slope : Control.Rapid H (fun i r => deriv (f i r) 0)

lemma flat (he : Minimum.Estimates hh Ξ g₁ y₁ c₁) :
    FlatStart p.H (fun i r => (Ξ i r).m) := by
  have hv := he.value.poly.add he.first.start hh
  have hs := he.slope.poly.add (he.first.speed.add (he.eigen.speed.mul he.second.start hh) hh) hh
  refine ⟨((Minimum.nu_small hh).left hv hh).congr ?_,
    ((Minimum.nu_small hh).left hs hh).congr ?_⟩
  · refine Eventually.of_forall fun i _ _ _ _ => Eventually.of_forall fun _ => ?_
    have hz := (Slope.positive hh i).ne'
    field_simp
    ring
  refine Eventually.of_forall fun i _ _ _ _ => Eventually.of_forall fun _ => ?_
  rw [sub_add_cancel,mul_div_cancel₀ _ (Slope.positive hh i).ne']

lemma FlatStart.product (ha : FlatStart p.H f₁) (hf : Track hh f₁) (hg : Track hh g₁) :
    FlatStart p.H (fun i r t => f₁ i r t * g₁ i r t) := by
  refine ⟨ha.value.left hg.start hh,
    ((ha.slope.left hg.start hh).add (ha.value.left hg.speed hh)).congr ?_⟩
  filter_upwards [hf.regular,hg.regular] with i hi hj r u hr hu
  filter_upwards [hi r u hr hu,hj r u hr hu] with a ha hb
  exact deriv_fun_mul (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp))

lemma rapid_bound {F : ℕ → Controls → ℝ} (hf : Control.Rapid p.H F) (hh : Down p.H)
    (hC : 0 < C) (q : ℝ) :
    ∀ᶠ i in atTop, ∀ r, Box r → |F i r| ≤ C * p.H i^q := by
  have hz := (hf.left (Rate.power hh (-q)).poly hh).vanish hh
  filter_upwards [hz.real hC] with i hi r hr
  have hp := Real.rpow_pos_of_pos (hh.1 i) q
  have h := (hi r hr).1
  change |F i r * p.H i ^ (-q)| ≤ C at h
  rw [Real.rpow_neg (hh.1 i).le,← div_eq_mul_inv,abs_div,abs_of_pos hp] at h
  exact (div_le_iff₀ hp).mp h

lemma FlatStart.tiny (ha : FlatStart p.H f₁) (hh : Down p.H) (hc : 0 < c) (q : ℝ) :
    ∀ᶠ i in atTop, ∀ r, Box r → Tiny (f₁ i r) (p.H i ^ q) c := by
  have hs : 0 < c^2/32 := by positivity
  filter_upwards [rapid_bound ha.value hh hs (q*2),rapid_bound ha.slope hh hs q]
    with i hi hj r hr
  rw [Tiny,← Real.rpow_mul_natCast (hh.1 i).le]
  norm_num
  exact ⟨hi _ hr,hj _ hr⟩


end Corner.PulseArc
