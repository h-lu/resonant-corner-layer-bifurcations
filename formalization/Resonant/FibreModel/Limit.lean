module
public import Resonant.FibreModel.Modes
public import Resonant.ModeTrial.Axial
public import Resonant.ModeTrial.Moment
public import Resonant.ModeTrial.Self
public import Resonant.ModeTrial.Joint

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.ModeTrial.Axial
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

lemma axial_radial (hf : Carrier.Radial F) (M : Cylinder)
    (he : ∀ z, Corner.A v.lower F z + μ*F z = G₀ z) :
    Axial v μ (tensor G₀ (Carrier.axial_weight M)) (tensor F (Carrier.axial_weight M)) := by
  intro z x
  rw [tensor_z (hf.reg.differentiable (by simp)),
    tensor_z (hf.first.reg.differentiable (by simp))]
  have hy := he z
  simp only [Corner.A,iteratedDeriv_succ,iteratedDeriv_zero] at hy
  have hh := congrArg Complex.ofReal hy
  simp only [tensor,Pi.mul_apply,Meridian.axial,Meridian.angular]
  push_cast at hh ⊢
  linear_combination Carrier.axial_weight M x * hh

lemma axial_response (hr : Carrier.Response v t p₀ F) (M : Cylinder) :
    Axial v (t*v.a) (ModeProduct.axial_leading v M) (tensor F (Carrier.axial_weight M)) :=
  axial_radial hr.radial M hr.solves.2.2
end Corner.ModeTrial

-- Fibre-weighted version of Resonant.ModeTrial.Moment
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

def axial_density (M : Cylinder) := avg (fun x => FibreMultiplier.leading M x ^ 2)

lemma axial_diag (hr : Carrier.Response v t p₀ F) (M : Cylinder) :
    bracket (ModeProduct.axial_leading v M) (tensor F (Carrier.axial_weight M)) =
      ((axial_density M * p₀:ℝ):ℂ) := by
  have he (x : ℝ) : ‖Carrier.axial_weight M x‖^2 = FibreMultiplier.leading M x ^ 2 := by
    rw [Carrier.axial_weight,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [ModeProduct.axial_leading,hr.diag he,axial_density,Complex.ofReal_mul,mul_comm]

lemma axial_pairing_limit (D : Estimates v S M) (hl : ScaleLimit R v M P Z₀ t)
    (hm : ModeProduct.AxialModel R v M Z₀ U) (hw : Controlled R 0 W)
    (hi : Inverse R v M P U W) (hr : Carrier.Response v t p₀ F) :
    Tendsto (fun i => (bracket (U i) (W i)).re) R.l (𝓝 (axial_density M * p₀)) := by
  have hg := Carrier.tensor_ok hr.radial (Carrier.axial_nzero D.smooth)
  have hf : rapidWave (ModeProduct.axial_leading v M) :=
    Carrier.tensor_ok (Carrier.source_rapid D.cal) (Carrier.axial_nzero D.smooth)
  have ht := limit D hl (axial_response hr M) hf hg hm.center.control hw hi
  have hx := hm.error
  have h₁ := vanishing (hw.pair hx (d := 3))
  have h₂ := vanishing (hx.pair (shifted R Z₀ hg) (d := 3))
  have hb := (Complex.continuous_re.tendsto _).comp ((h₁.add h₂).sub ht)
  rw [add_zero,sub_zero,Complex.zero_re] at hb
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hn := hb.norm
  rw [norm_zero] at hn
  refine hn.congr' ?_
  filter_upwards [hm.center.control.rapid,hi.rapid] with i hu hh
  simp only [Function.comp_apply]
  rw [← comparison hu (spin_rapid hf _) (spin_rapid hg _) hh,spin_pair,axial_diag hr,
    Complex.ofReal_re]

lemma axial_nonresonant (D : Estimates v S M) (hl : ScaleLimit R v M P Z₀ t)
    (H : Large R N) (hz : Gaps R v M P) (hm : ModeProduct.AxialModel R v M Z₀ U)
    (ho : OpenDisk R S M P N Z₀ r b)
    (ht : 0 ≤ t) (hn : t ≠ 1) (hp : ResolventMoment v t p₀) :
    Tendsto (fun i => moment v M (R.h i) (P i) (U i)) R.l (𝓝 (axial_density M * p₀)) := by
  obtain ⟨F,hr⟩ := Carrier.response D.cal ht hn hp
  have hi := ModeProduct.solved_along D hz hm.center.control.rapid
  exact axial_pairing_limit D hl hm (ho.control D H hz hm.center hi) hi hr
end Corner.ModeTrial

-- Fibre-weighted version of Resonant.ModeTrial.Self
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

lemma axial_zero_mode (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀)
    (H : Track R v M N m₀ s) (hp : ResolventMoment v 0 p₀) :
    Tendsto (fun i => moment v M (R.h i) 0 (axial_sourceK M (R.h i)
      (SlowDemod.wave R ψ N m₀ i))) R.l (𝓝 (axial_density M * p₀)) := by
  obtain ⟨r,b,hb⟩ := (zero_limit R v M).zero D.toEstimates H.bound (by norm_num)
  exact axial_nonresonant D.toEstimates (zero_limit R v M) H.large H.gap₀
    (ModeProduct.axial_model D h false) hb le_rfl (by norm_num) hp

lemma axial_both_modes (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀)
    (H : Track R v M N m₀ s) (hp : ResolventMoment v 4 p₀) :
    Tendsto (fun i => moment v M (R.h i) (2*m₀ i) (axial_sourceW M (R.h i)
      (SlowDemod.wave R ψ N m₀ i))) R.l (𝓝 (axial_density M * p₀)) := by
  obtain ⟨r,b,hb⟩ := H.both_limit.two D.toEstimates H.bound (by norm_num)
  exact axial_nonresonant D.toEstimates H.both_limit H.large H.gap₂
    (ModeProduct.axial_model D h true) hb (by norm_num) (by norm_num) hp

lemma axial_self_limit (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀)
    (H : Track R v M N m₀ s) (hb : AxialBstar v M b) :
    Tendsto (fun i => ModeProduct.axial_coeffB v M ψ (R.h i) (N i) (m₀ i)) R.l (𝓝 b) := by
  obtain ⟨p,q,hp,hq,rfl,_⟩ := hb
  have ht := ((axial_zero_mode D h H hp).const_mul (-4)).sub ((axial_both_modes D h H hq).const_mul 2)
  rw [show -4*(axial_density M*p)-2*(axial_density M*q) = -axial_density M*(4*p+2*q) by ring] at ht
  exact ht

lemma axial_convergence (D : Setting v S M L ψ) (hb : AxialBstar v M b) :
    ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
      |ModeProduct.axial_coeffB v M ψ h n m - b| ≤ ε := by
  intro ε hε
  apply all_centers D
  intro R _ N m₀ s h H
  filter_upwards [Metric.tendsto_nhds.mp (axial_self_limit D h H hb) ε hε] with i hi
  rw [Real.dist_eq] at hi
  exact hi.le
end Corner.ModeTrial

-- Fibre-weighted version of Resonant.ModeTrial.Joint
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

lemma axial_first_mode (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀)
    (H : Track R v M N m₀ s) (hne : s ≠ 1/4) (hp : ResolventMoment v (4*s) p₀) :
    Tendsto (fun i => moment v M (R.h i) 0 (axial_sourceW M (R.h i)
      (SlowDemod.wave R ψ N m₀ i))) R.l (𝓝 (axial_density M * p₀)) := by
  have ht : 4*s ≠ 1 := by intro he; apply hne; linarith
  obtain ⟨r,b,hb⟩ := H.first_limit.two D.toEstimates H.bound ht
  exact axial_nonresonant D.toEstimates H.first_limit H.large H.gap₀ (ModeProduct.axial_model D h true) hb
    (mul_nonneg (by norm_num) H.interval.1) ht hp

lemma axial_second_mode (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀)
    (H : Track R v M N m₀ s) (hne : s ≠ 3/4) (hp : ResolventMoment v (4-4*s) p₀) :
    Tendsto (fun i => moment v M (R.h i) (2*m₀ i) (axial_sourceK M (R.h i)
      (SlowDemod.wave R ψ N m₀ i))) R.l (𝓝 (axial_density M * p₀)) := by
  have ht : 4-4*s ≠ 1 := by intro he; apply hne; linarith
  obtain ⟨r,b,hb⟩ := H.second_limit.zero D.toEstimates H.bound ht
  exact axial_nonresonant D.toEstimates H.second_limit H.large H.gap₂ (ModeProduct.axial_model D h false) hb
    (by linarith [H.interval.2]) ht hp

def axial_limitB (M : Cylinder) (J₀ : Line) := -axial_density M * (4*J₀ 0+2*J₀ 4)

def axial_limitC (M : Cylinder) (J₀ : Line) (s : ℝ) :=
  -4*axial_density M * (J₀ 0 + J₀ (4*s) + J₀ (4-4*s))

lemma axial_joint_limit (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀)
    (H : Track R v M N m₀ s) (h₁ : s ≠ 1/4) (h₂ : s ≠ 3/4)
    {J₀ : Line} (hJ : Moments v J₀) :
    Tendsto (fun i => ModeProduct.axial_coeffC v M ψ (R.h i) (N i) (m₀ i)) R.l
      (𝓝 (axial_limitC M J₀ s)) := by
  have hp := axial_zero_mode D h H (hJ 0 le_rfl (by norm_num))
  have hq := axial_first_mode D h H h₁ (hJ _ (by linarith [H.interval.1]) (by
    intro he; apply h₁; linarith))
  have hr := axial_second_mode D h H h₂ (hJ _ (by linarith [H.interval.2]) (by
    intro he; apply h₂; linarith))
  have ht := ((hp.add hq).add hr).const_mul (-4)
  rw [← mul_add,← mul_add,← mul_assoc] at ht
  exact ht
end Corner.ModeTrial
