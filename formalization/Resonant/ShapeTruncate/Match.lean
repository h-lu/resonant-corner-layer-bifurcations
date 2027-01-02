module
public import Resonant.ShapeTruncate.Short

@[expose] public noncomputable section
namespace Corner.ShapeTruncate
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (Ready)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : Block v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeRemainder (Params base region)
open ShapeOrbit (tilt poly delay)
open ShapeTransport (coeff)
variable {k o J : ℕ} {p : Params} {y : Plane}

lemma lead (v : Normal) : Ripple.ground v = LeadingWave v 0 := by
  funext z x
  change (v.φ z:ℂ) = phase 0 * (v.φ z:ℂ)
  rw [Orbit.phase_zero,one_mul]

lemma term (U : ShapeAmp.Terms) (hh : 0 < h) (ρ : ℝ) (n l : ℕ) :
    (step ρ n:ℂ)^l • U l (ρ,momentum ρ h n) = h^l • coeff U l ρ (momentum ρ h n) := by
  rw [step_eq hh.ne',Complex.ofReal_div,div_pow,div_eq_mul_inv,← Complex.ofReal_pow,
    mul_smul,ShapeTransport.coeff]
  funext z x
  simp [Complex.real_smul]

lemma sum (ha : U 0 = fun _ => Ripple.ground v) (hh : 0 < h)
    (ρ : ℝ) (n J : ℕ) :
    ShapeTrial.poly U (J+1) ρ h n = LeadingWave v 0 +
      ∑ l ∈ Finset.range J, h^(l+1) • coeff U (l+1) ρ (momentum ρ h n) := by
  rw [ShapeTrial.poly,Triangular.eval,Finset.sum_range_succ',pow_zero,one_smul,ha,
    lead,add_comm]
  exact congrArg (LeadingWave v 0 + ·) (Finset.sum_congr rfl (fun i _ => term U hh ρ n (i+1)))

def remainder (B : Block v P) (U : ShapeAmp.Terms) (J : ℕ) (ρ h : ℝ) (n m : ℕ)
    (y : Plane) : Wave :=
  let r := ρ*Real.exp y.2
  let H := h*Real.exp y.1
  let t := meridianK (B.Y r) H n
  demodulate n (ShapeFrame.waves B r H n m) - LeadingWave v 0 -
    ∑ l ∈ Finset.range J, H^(l+1) • coeff U (l+1) r t

lemma match_remainder (B : Block v P) (ha : U 0 = fun _ => Ripple.ground v)
    (hh : 0 < h) (ρ : ℝ) (n m J : ℕ) :
    difference B U (J+1) ρ h n m = remainder B U J ρ h n m := by
  funext y
  rw [difference,ShapeOrbit.poly_eq,sum ha (mul_pos hh (Real.exp_pos _)),← sub_sub]
  rfl

lemma constant (B : Block v P) (U : ShapeAmp.Terms) (ρ h : ℝ) (n m : ℕ) :
    remainder B U 0 ρ h n m = fun y : Plane =>
      demodulate n (ShapeFrame.waves B (ρ*Real.exp y.2) (h*Real.exp y.1) n m) -
        Ripple.ground v := by
  funext y
  simp [remainder,lead]

end Corner.ShapeTruncate
