module
public import Resonant.FibreShape.Anchors
public import Resonant.PoleOrder.Pairing
public import Resonant.PoleOrder.Test
public import Resonant.PoleOrder.Coefficient
public import Resonant.PoleOrder.Equivalent

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.PoleOrder.Pairing
namespace Corner.PoleOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (axial_force Sources)
open Quartic (Gap)
open PoleForm (axial_changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}
variable {κ ν : Bool}
variable {V W U₀ U₁ U₂ : ι → ℝ} {E₀ : ι → ℝ} {Z : ι → graph S.A}
open PoleInverse (Solution axial_vector axial_amount energyLimit)
open PoleForm (main)

def axial_size (S : Scale) (G : AxialBlock v P) (κ τ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ) :=
  fun i => normE (G.Y x) (R.h i) (axial_vector S G κ τ x (R.h i) (N i) (D i))

def axial_slopes (G : AxialBlock v P) (κ τ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ)
    (Y T : ι → ℝ) := fun i => axial_sec G κ τ x (Y i) (R.h i) (T i) (N i) (D i)
include H₀ hs

lemma axial_change_source (κ τ : Bool) : Lower R (axial_size S G κ τ x R N D) (fun i =>
    errSource S (axial_force G τ x (R.h i) (N i) (D i)) (axial_force G τ (Y i) (T i) (N i) (D i))
      (axial_vector S G κ τ x (R.h i) (N i) (D i)) (axial_vector S G κ τ (Y i) (T i) (N i) (D i))
      (Y i-x)) := by
  obtain ⟨A,hA,ha⟩ := PoleSource.axial_sources H₀
  apply first_order (C := Real.sqrt period*A)
  filter_upwards [axial_apart H₀,ha,PoleInverse.axial_close H₀ hs κ τ one_pos] with i hi he hc
  exact source_estimate hi (he τ) hA hc

lemma axial_change_vector (κ τ : Bool) : Lower R (axial_size S G κ τ x R N D) (fun i =>
    errForm (axial_changeOp S G x (Y i) (R.h i) (T i) (degree κ (D i)))
      (axial_vector S G κ τ x (R.h i) (N i) (D i)) (axial_vector S G κ τ (Y i) (T i) (N i) (D i))
      (Y i-x)) := by
  obtain ⟨B,hB,hb⟩ := PoleInverse.axial_variation H₀ hs κ
  apply mixed hB
  intro ε hε
  filter_upwards [axial_apart H₀,hb,PoleInverse.axial_close H₀ hs κ τ hε] with i hi he hc
  exact form_estimate hi he hB hc

lemma axial_change_form (κ τ : Bool) : Lower R (axial_size S G κ τ x R N D) (fun i =>
    let u := axial_vector S G κ τ x (R.h i) (N i) (D i)
    energy (axial_changeOp S G x (Y i) (R.h i) (T i) (degree κ (D i))) u / (Y i-x) -
      principal (G.Y x) (R.h i) x s (energyLimit v s κ) u) := by
  apply tiny
  intro ε hε
  filter_upwards [axial_apart H₀,
    PoleForm.axial_approximation H₀ hs (PoleInverse.axial_degree_limit H₀ κ) hε] with i hi he
  dsimp only [axial_size,principal]
  rw [div_sub' hi,abs_div,div_le_iff₀ (abs_pos.mpr hi),normE_sq,mul_right_comm ε]
  exact he _

theorem axial_pairing (κ τ : Bool) : Lower R (axial_size S G κ τ x R N D) (fun i =>
    axial_slopes G κ τ x R N D Y T i +
      principal (G.Y x) (R.h i) x s (energyLimit v s κ)
        (axial_vector S G κ τ x (R.h i) (N i) (D i))) := by
  refine (((axial_change_source H₀ hs κ τ).sub (axial_change_vector H₀ hs κ τ)).sub
    (axial_change_form H₀ hs κ τ)).congr ?_
  filter_upwards [PoleSource.axial_allowed H₀,PoleInverse.axial_equations H₀ hs κ τ] with i hd he
  unfold axial_changeOp
  rw [← identity hd.1.valid he.1 he.2]
  unfold axial_slopes axial_sec PoleInverse.axial_amount
  ring
end Corner.PoleOrder

-- Fibre-weighted version of Resonant.PoleOrder.Test
namespace Corner.PoleOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (axial_force Sources)
open Quartic (Gap)
open PoleForm (changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}
variable {κ ν : Bool}
variable {V W U₀ U₁ U₂ : ι → ℝ} {E₀ : ι → ℝ} {Z : ι → graph S.A}
open PoleInverse (Solution axial_vector amount energyLimit)
open PoleForm (main)

def axial_initial (S : Scale) (G : AxialBlock v P) (κ τ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ) :=
  fun i => axial_vector S G κ τ x (R.h i) (N i) (D i)
include H₀ hs

lemma axial_test (κ τ : Bool) (he : ∀ i, normE (G.Y x) (R.h i) (Z i) ≤ axial_size S G κ τ x R N D i) :
    Lower R (axial_size S G κ τ x R N D) (fun i =>
      (⟪Z i,ModeCut.free S (G.Y x) (R.h i) (degree κ (D i))
        (axial_initial S G κ τ x R N D i)⟫_ℂ).re) := by
  let U := axial_initial S G κ τ x R N D
  let E := axial_size S G κ τ x R N D
  have hu : Lower R E (fun i => (⟪Z i,operator S (G.Y x) (R.h i) (degree κ (D i))
      (U i)⟫_ℂ).re) := by
    obtain ⟨A,hA,ha⟩ := PoleSource.axial_sources H₀
    refine (linear R E).mul_abs (C := Real.sqrt period*A) (by positivity) ?_
    filter_upwards [ha,PoleInverse.axial_equations H₀ hs κ τ] with i hi hj
    exact force_bound hj.1.eq hj.1.rapid (hi τ).first (he i)
  have hp : Lower R E (fun i => (⟪Z i,Strip.patch S (G.Y x) (R.h i) (U i)⟫_ℂ).re) := by
    apply tiny
    intro ε hε
    filter_upwards [PoleForm.axial_patch_small H₀ hs hε,PoleSource.axial_allowed H₀] with i hi hj
    exact patch_bound hj.1.valid hε hi (he i)
  refine (hu.sub hp).congr (Eventually.of_forall fun i => ?_)
  rw [ModeCut.operator_eq,Complex.add_re,add_sub_cancel_right]

lemma axial_free (κ τ : Bool) : Lower R (axial_size S G κ τ x R N D) (fun i =>
    energy (ModeCut.free S (G.Y x) (R.h i) (degree κ (D i))) (axial_initial S G κ τ x R N D i)) :=
  axial_test (Z := axial_initial S G κ τ x R N D) H₀ hs κ τ (fun _ => le_rfl)

lemma axial_high (κ τ : Bool) : Lower R (axial_size S G κ τ x R N D)
    (fun i => excess v (G.Y x) (R.h i) (axial_initial S G κ τ x R N D i)) := by
  obtain ⟨γ,hg⟩ := Rungs.ground G.cal hs
  have ha := G.cal.a_pos
  have hp := hg.pos
  have ht := axial_test (Z := fun i => ModeCut.keep higher (axial_initial S G κ τ x R N D i)) H₀ hs κ τ
    (fun _ => ModeCut.contract ..)
  exact ht.mul_abs (C := 1+v.a/γ) (by positivity)
    (Eventually.of_forall fun _ => excess_bound hg ha ..)
end Corner.PoleOrder

-- Fibre-weighted version of Resonant.PoleOrder.Coefficient
namespace Corner.PoleOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (force Sources)
open Quartic (Gap)
open PoleForm (changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}
variable {κ ν : Bool}
variable {V W U₀ U₁ U₂ : ι → ℝ} {E₀ : ι → ℝ} {Z : ι → graph S.A}
open PoleInverse (Solution axial_vector amount energyLimit)
open PoleForm (main)

def axial_mass (S : Scale) (G : AxialBlock v P) (κ τ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ) :=
  fun i => Rayleigh.mass (axial_initial S G κ τ x R N D i)

lemma axial_mass_le_size (S : Scale) (G : AxialBlock v P) (κ τ : Bool) (x : ℝ) (R : Regime ι)
    (N D : ι → ℕ) (i : ι) : |axial_mass S G κ τ x R N D i| ≤ (axial_size S G κ τ x R N D i)^2 := by
  rw [axial_size,normE_sq,axial_mass,abs_of_nonneg (show 0 ≤ Rayleigh.mass _ from sq_nonneg _)]
  exact mass_weight ..
include H₀ hs

lemma axial_central (κ τ : Bool) : Lower R (axial_size S G κ τ x R N D) (fun i =>
    energy (Strip.central S (G.Y x) (R.h i)) (axial_initial S G κ τ x R N D i) +
      energyLimit v s κ * axial_mass S G κ τ x R N D i) := by
  have ht := drift (PoleInverse.axial_degree_limit H₀ κ)
    (Eventually.of_forall (axial_mass_le_size S G κ τ x R N D))
  refine ((axial_free H₀ hs κ τ).sub ht).congr (Eventually.of_forall fun i => ?_)
  rw [ModeCut.free,Rayleigh.energy_add]
  unfold axial_mass
  ring

lemma axial_size_error (κ τ : Bool) : Lower R (axial_size S G κ τ x R N D) (fun i =>
    axial_size S G κ τ x R N D i ^ 2 -
      (S.d - energyLimit v s κ)*axial_mass S G κ τ x R N D i) := by
  refine (axial_central H₀ hs κ τ).congr (Eventually.of_forall fun i => ?_)
  rw [axial_size,normE_sq,Rungs.weight]
  unfold axial_mass axial_initial
  ring

lemma axial_angular (κ τ : Bool) : Lower R (axial_size S G κ τ x R N D) (fun i =>
    angularEnergy (G.Y x) (R.h i) (axial_initial S G κ τ x R N D i) -
      (v.a-energyLimit v s κ)*axial_mass S G κ τ x R N D i) := by
  refine ((axial_central H₀ hs κ τ).sub (axial_high H₀ hs κ τ)).congr (Eventually.of_forall fun i => ?_)
  unfold excess axial_mass
  ring

theorem axial_coefficient (κ τ : Bool) : Lower R (axial_size S G κ τ x R N D) (fun i =>
    axial_slopes G κ τ x R N D Y T i +
      leading v x s (energyLimit v s κ) * axial_mass S G κ τ x R N D i) := by
  refine ((axial_pairing H₀ hs κ τ).sub ((axial_angular H₀ hs κ τ).scale (2*(1-s)/x))).congr
    (Eventually.of_forall fun i => ?_)
  unfold principal main leading axial_mass axial_initial
  ring
end Corner.PoleOrder

-- Fibre-weighted version of Resonant.PoleOrder.Equivalent
namespace Corner.PoleOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (axial_force Sources)
open Quartic (Gap)
open PoleForm (changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}
variable {κ ν : Bool}
variable {V W U₀ U₁ U₂ : ι → ℝ} {E₀ : ι → ℝ} {Z : ι → graph S.A}
open PoleInverse (Solution axial_vector amount energyLimit)
open PoleForm (main)
open SlowSup (Controlled)

def axial_inverse (G : AxialBlock v P) (κ τ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ) :=
  fun i => solve v (G.Y x) (R.h i) (degree κ (D i)) (axial_force G τ x (R.h i) (N i) (D i))
include H₀ hs

lemma axial_mass_eq (κ τ : Bool) : ∀ᶠ i in R.l, axial_mass S G κ τ x R N D i =
    period * waveNorm (axial_inverse G κ τ x R N D i)^2 :=
  (PoleInverse.axial_equations H₀ hs κ τ).mono fun _ he => he.1.represents.norm_sq

lemma axial_mass_iff (κ τ : Bool) : Bounded R (axial_mass S G κ τ x R N D) ↔
    Controlled R 0 (axial_inverse G κ τ x R N D) := by
  have hp := Meridian.positive
  constructor
  · rintro ⟨C,hC,hc⟩
    refine ⟨(PoleInverse.axial_equations H₀ hs κ τ).mono (fun _ he => he.1.solved.1),
      Real.sqrt (C/period),by positivity,?_⟩
    filter_upwards [axial_mass_eq H₀ hs κ τ,hc] with i he hi
    rw [he,mul_comm] at hi
    rw [zpow_zero,mul_one]
    exact ⟨Quartic.wave_nonneg _,Real.le_sqrt_of_sq_le ((le_div_iff₀ hp).mpr
      ((le_abs_self _).trans hi))⟩
  intro h
  obtain ⟨C,hC,hc⟩ := h.norm
  refine ⟨period*C^2,by positivity,?_⟩
  filter_upwards [axial_mass_eq H₀ hs κ τ,hc] with i he hi
  rw [zpow_zero,mul_one] at hi
  rw [he,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.1 hi.2 2) hp.le

lemma axial_bounded (κ τ : Bool) (h : Controlled R 0 (axial_inverse G κ τ x R N D)) :
    Bounded R (axial_slopes G κ τ x R N D Y T) := by
  have hm := (axial_mass_iff H₀ hs κ τ).mpr h
  have he := (axial_size_error H₀ hs κ τ).add
    ((hm.scale (S.d - energyLimit v s κ)).lower (axial_size S G κ τ x R N D))
  have hb : Bounded R (axial_size S G κ τ x R N D) :=
    Lower.square (he.congr (Eventually.of_forall fun _ => by ring))
  have hu := (axial_coefficient H₀ hs κ τ).bounded hb
  exact (hu.sub (hm.scale (leading v x s (energyLimit v s κ)))).congr
    (Eventually.of_forall fun _ => by ring)

lemma axial_converse (κ τ : Bool) (hn : leading v x s (energyLimit v s κ) ≠ 0)
    (hb : Bounded R (axial_slopes G κ τ x R N D Y T)) :
    Controlled R 0 (axial_inverse G κ τ x R N D) := by
  have hu := (axial_coefficient H₀ hs κ τ).sub (hb.lower (axial_size S G κ τ x R N D))
  have hm : Lower R (axial_size S G κ τ x R N D) (axial_mass S G κ τ x R N D) :=
    Lower.of_scale (hu.congr (Eventually.of_forall fun _ => by ring)) hn
  have he := (axial_size_error H₀ hs κ τ).add (hm.scale (S.d - energyLimit v s κ))
  exact (axial_mass_iff H₀ hs κ τ).mp (hm.bounded
    (Lower.square (he.congr (Eventually.of_forall fun _ => by ring))))
end Corner.PoleOrder
