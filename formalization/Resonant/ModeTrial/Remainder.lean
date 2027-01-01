module
public import Resonant.ModeTrial.Axial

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

lemma shifted (R : Regime ι) (Z : ι → ℤ) (hf : rapidWave f) :
    Controlled R 0 (fun i => spin (Z i) f) :=
  ⟨Eventually.of_forall fun _ => spin_rapid hf _,(Budget.const R (Quartic.wave_nonneg f)).congr
    (Eventually.of_forall fun _ => spin_norm _ _)⟩

lemma multiplier (hf : Controlled R d U) (hs : Budget R d₁ (fun i => ‖A₀ i‖))
    (he : d₂ ≤ d₁ + d := by omega) :
    Controlled R d₂ (fun i => A₀ i • U i) := by
  refine ⟨hf.rapid.mono fun _ hi => smul_rapid hi _,(hs.mul' hf.norm he).congr ?_⟩
  filter_upwards [hf.rapid] with i hi
  rw [Trial.wave_smul hi]

lemma bound_offset (hl : ScaleLimit R v M P Z₀ t) :
    Budget R 0 (fun i => |off M (R.h i) (Z₀ i) μ|) := by
  refine (Budget.const R (show 0 ≤ |v.a*t|+1+|μ| by positivity)).mono
    (fun _ => abs_nonneg _) ?_
  filter_upwards [Tendsto.eventually hl (Iic_mem_nhds
    ((le_abs_self (v.a*t)).trans_lt (lt_add_one _)))] with i hi
  unfold off
  refine (abs_sub _ _).trans (add_le_add_left ?_ _)
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hi

lemma bound_tangent (hl : ScaleLimit R v M P Z₀ t) :
    Budget R 0 (fun i => |R.h i*M.ρ*(Z₀ i:ℝ)|) := by
  refine Budget.congr (Budget.sqrt (d := 0)
    ((bound_offset (μ := 0) hl).lower (by decide))) ?_
  filter_upwards with i
  rw [off,sub_zero,abs_of_nonneg (sq_nonneg (R.h i*M.ρ*(Z₀ i:ℝ))),Real.sqrt_sq_eq_abs]

lemma bound_drift (hl : ScaleLimit R v M P Z₀ t) :
    Budget R 10 (fun i => ‖drift M (R.h i) (Z₀ i)‖) := by
  have hb := ((Budget.height R).mul (bound_tangent hl)).scale (show 0 ≤ 2*|M.ρ| by positivity)
  refine hb.congr ?_
  filter_upwards [R.pos] with i hi
  simp only [drift,ModePrimitive.shift,norm_mul,norm_neg,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_intCast,abs_mul,abs_pow,
    abs_of_pos hi,show ‖(2:ℂ)‖ = 2 by norm_num]
  ring

lemma bound_rest (hl : ScaleLimit R v M P Z₀ t) (hg : rapidWave g) :
    Controlled R 10 (fun i => rest M (R.h i) (Z₀ i) g) := by
  have hb : Budget R 20 (fun i => |-((R.h i*M.ρ)^2)|) := by
    refine (((Budget.height R).mul (Budget.height R)).scale (sq_nonneg M.ρ)).congr
      (Eventually.of_forall fun i => ?_)
    rw [abs_neg,abs_of_nonneg (sq_nonneg _)]
    ring
  exact (multiplier (shifted R Z₀ (dx_rapid hg)) (bound_drift hl) (d₂ := 10)).add
    (SlowTrial.scaled (shifted R Z₀ (dx_rapid (dx_rapid hg))) hb)

lemma bound_output (hl : ScaleLimit R v M P Z₀ t) (hf : rapidWave f) (hg : rapidWave g) (μ : ℝ) :
    Controlled R 0 (fun i => output M (R.h i) (Z₀ i) μ f g) :=
  ((shifted R Z₀ hf).add (SlowTrial.scaled (shifted R Z₀ hg) (bound_offset hl))).add
    ((bound_rest hl hg).lower (by decide))

end Corner.ModeTrial
