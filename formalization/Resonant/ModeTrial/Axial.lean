module
public import Resonant.ModeProduct.Mixed

@[expose] public noncomputable section
namespace Corner.ModeTrial
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open ModePrimitive (shift Far Apart loss loss_nn)
open SlowEnergy (Thin price price_nn angle)
open SlowSup (Angular Controlled Estimates)
open CubicDecay (Bounded Slow)
open Away (Regime Cost Rate)
variable {f₁ g₁ f₂ g₂ : Wave} {ι : Type} {R : Regime ι} {U V W : ι → Wave}
  {N P : ι → ℕ} {Z₀ Z₁ : ι → ℤ} {X₁ X₂ X₃ : ι → ℝ} {d d₁ d₂ : ℤ}
  {Y Y₁ Y₂ : ι → graph S.A} {I₀ K₀ : ι → Set Meridian.Index}
open ModeSource (spin)
open SlowSup renaming Bound → Budget
open SlowEnergy renaming root → tenth
variable {A₀ A₁ : ι → ℂ} {F₀ F₁ : ι → graph S.A → ℂ}
open ModeRate
open Quartic (Gap)
variable {G : ι → Wave}
open ModeLocal
open ModeRate renaming Flat → Negligible

open ModeShell
variable {m₀ : ι → ℕ} {κ μ ξ : ℝ}
open ModeGap
open ModeSource (spin_zero spin_mul spin_star spin_rapid spin_norm spin_cast)
open SlowSource (rhs partner)
open SlowDemod (envelope)
open Carrier (forcingLine)
open ModeProduct (solve moment)
open Quartic (bracket_add bracket_mul bracket_conj inverse_symm)
variable {F G₀ : Line} {a₀ : ℝ → ℂ} {p₀ : ℝ}

def Axial (v : Normal) (μ : ℝ) (f g : Wave) :=
  ∀ z x, ((2*v.lower z:ℝ):ℂ) * g z x =
    dz (dz g) z x + (f z x - (μ:ℂ)*g z x)

lemma radial (hf : Carrier.Radial F) (M : Cylinder)
    (he : ∀ z, Corner.A v.lower F z + μ*F z = G₀ z) :
    Axial v μ (tensor G₀ (Carrier.weight M)) (tensor F (Carrier.weight M)) := by
  intro z x
  rw [tensor_z (hf.reg.differentiable (by simp)),
    tensor_z (hf.first.reg.differentiable (by simp))]
  have hy := he z
  simp only [Corner.A,iteratedDeriv_succ,iteratedDeriv_zero] at hy
  have hh := congrArg Complex.ofReal hy
  simp only [tensor,Pi.mul_apply,Meridian.axial,Meridian.angular]
  push_cast at hh ⊢
  linear_combination Carrier.weight M x * hh

lemma response (hr : Carrier.Response v t p₀ F) (M : Cylinder) :
    Axial v (t*v.a) (ModeProduct.leading v M) (tensor F (Carrier.weight M)) :=
  radial hr.radial M hr.solves.2.2

lemma spin_dz (hf : rapidWave f) (z : ℤ) : dz (spin z f) = spin z (dz f) := by
  funext u x
  exact ((has_dz hf u x).const_mul (phase (z*x))).deriv

lemma spin_pair (z : ℤ) (f g : Wave) :
    bracket (spin z f) (spin z g) = bracket f g := by
  unfold bracket
  congr 1
  funext u x
  simp only [spin,star_mul]
  rw [mul_assoc,← mul_assoc (star (phase _)),Orbit.phase_cancel,one_mul]

lemma spin_second (hf : rapidWave f) (z : ℤ) :
    dx (dx (spin z f)) = ((-((z:ℂ)^2)) • spin z f +
      (2 * shift z) • spin z (dx f)) + spin z (dx (dx f)) := by
  have hd : dx (shift z • spin z f + spin z (dx f)) =
      shift z • dx (spin z f) + dx (spin z (dx f)) := by
    funext u x
    exact (((has_dx (spin_rapid hf z) u x).const_mul (shift z)).add
      (has_dx (spin_rapid (dx_rapid hf) z) u x)).deriv
  rw [ModeSource.spin_dx hf,hd,ModeSource.spin_dx hf,ModeSource.spin_dx (dx_rapid hf)]
  funext u x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ModePrimitive.shift]
  linear_combination (z:ℂ)^2 * (spin z f u x) * Complex.I_sq

def drift (M : Cylinder) (h : ℝ) (z : ℤ) :=
  (-((h*M.ρ)^2:ℝ):ℂ) * (2 * shift z)
def rest (M : Cylinder) (h : ℝ) (z : ℤ) (g : Wave) :=
  drift M h z • spin z (dx g) + ((-((h*M.ρ)^2):ℝ):ℂ) • spin z (dx (dx g))
def off (M : Cylinder) (h : ℝ) (z : ℤ) (μ : ℝ) := (h*M.ρ*(z:ℝ))^2 - μ
def output (M : Cylinder) (h : ℝ) (z : ℤ) (μ : ℝ) (f g : Wave) :=
  spin z f + (off M h z μ:ℂ) • spin z g + rest M h z g

lemma Axial.strong (he : Axial v μ f g) (hg : rapidWave g) (M : Cylinder) (h : ℝ) (z : ℤ) :
    Carrier.Strong v M h (output M h z μ f g) (spin z g) := by
  intro u x
  rw [spin_second hg,spin_dz hg,spin_dz (dz_rapid hg)]
  have hx := he u x
  simp only [output,rest,Pi.add_apply,Pi.smul_apply,smul_eq_mul,drift,off,spin]
  push_cast at hx ⊢
  linear_combination phase (z*x) * hx

end Corner.ModeTrial
