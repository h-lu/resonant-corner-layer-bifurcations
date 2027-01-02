module
public import Resonant.ModeShell.Transfer

@[expose] public noncomputable section
namespace Corner.ModeShell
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

lemma Guard.outside (G : Guard R S M P N Z₀ r b) (E : Estimates v S M) (H : Large R N)
    (hz : Gaps R v M P) (hu : Centered R Z₀ U) (hi : Inverse R v M P U W)
    (hv : Controlled R d V) :
    Negligible R (fun i => ‖source S V i (keep (exterior Z₀ N r i) (place S (W i)))‖) := by
  obtain ⟨X,hx⟩ := exists_inverse E hz hv.rapid
  exact G.test E H (hi.equation E hu.control.rapid) (hi.energy E hz hu.control) hu
    (hx.equation E hv.rapid) (hx.energy E hz hv)

lemma mass_identity (I : Set Meridian.Index) (S : Scale) (hf : rapidWave f) :
    ‖⟪J S.A (keep I (place S f)),rep f⟫_ℂ‖ = ‖J S.A (keep I (place S f))‖^2 := by
  rw [← represented S hf,← apply_keep (ModeCut.mem I _),inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

lemma Guard.mass (G : Guard R S M P N Z₀ r b) (E : Estimates v S M) (H : Large R N)
    (hz : Gaps R v M P) (hu : Centered R Z₀ U) (hi : Inverse R v M P U W) :
    Negligible R (fun i => ‖J S.A (keep (exterior Z₀ N r i) (place S (W i)))‖) := by
  have hb := G.outside E H hz hu hi (hi.coarse E hz hu.control)
  intro d
  refine (Budget.sqrt (hb (d+d))).congr ?_
  filter_upwards [hi.rapid] with i hh
  rw [source,mass_identity _ _ hh,Real.sqrt_sq (norm_nonneg _)]

lemma two_centers (z w : ℤ) (n : ℕ) (hr : r ≤ 1) (hw : 2*(n:ℝ) ≤ |(z:ℝ)-w|) :
    Far (disk z n r) w (1*n) := by
  intro p hp
  have ha := abs_sub_le (z:ℝ) p.2 w
  rw [abs_sub_comm (z:ℝ) (p.2:ℝ)] at ha
  change |(p.2:ℝ)-z| ≤ r*n at hp
  linarith only [hw,ha,hp,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n : (0:ℝ) ≤ _)]

lemma Guard.pair (G : Guard R S M P N Z₀ r b) (E : Estimates v S M) (H : Large R N)
    (hz : Gaps R v M P) (hu : Centered R Z₀ U) (hi : Inverse R v M P U W)
    (hv : Centered R Z₁ V) (hs : ∀ᶠ i in R.l, 2*(N i:ℝ) ≤ |(Z₀ i:ℝ)-Z₁ i|) :
    Negligible R (fun i => ‖bracket (W i) (V i)‖) := by
  have hf : ∀ᶠ i in R.l, Far (core Z₀ N r i) (Z₁ i) (1*N i) :=
    hs.mono fun i he => two_centers _ _ _ (by linarith [G.outer,G.pos]) he
  have ha : Negligible R (fun i => ‖source S V i (keep (core Z₀ N r i) (place S (W i)))‖) := by
    intro d
    exact (hv.outside H one_pos hf S M (d+80)).test
      (Eventually.of_forall fun _ => ModeCut.mem _ _) ((hi.energy E hz hu.control).project _)
  have hb := G.outside E H hz hu hi hv.control
  refine ((ha.plus hb).scale (inv_nonneg.mpr Meridian.positive.le)).congr ?_
  filter_upwards [hi.rapid,hv.control.rapid] with i hw hv
  unfold source core exterior
  rw [← inner_add_left,← map_add,keep_compl,represented S hw,
    (read (Meridian.mem hw)).scalar (read (Meridian.mem hv)),norm_mul,Complex.norm_real,
    Real.norm_of_nonneg Meridian.positive.le,inv_mul_cancel_left₀ Meridian.positive.ne']

end Corner.ModeShell
