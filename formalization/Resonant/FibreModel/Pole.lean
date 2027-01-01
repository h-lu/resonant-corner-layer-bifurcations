module
public import Resonant.FibreModel.Signs
public import Resonant.PoleSource.Source
public import Resonant.SpinMoment.Stable
public import Resonant.SpinMoment.Close
public import Resonant.SpinSource.Diff
public import Resonant.SpinSource.Close
public import Resonant.PoleTest.Ground

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.PoleSource.Source
namespace Corner.PoleSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)
open ShapeSpeed (path)
open PolePath
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Strip (Plane)
open Meridian
open Carrier (axial_mult factors product_norm)
open SlowSource (axial_rhs partner)
variable {M' : Cylinder} {u w : Wave}

lemma axial_source_formula (τ : Bool) (M : Cylinder) (h : ℝ) (u : Wave) :
    axial_rhs τ M h u = axial_mult M h u * partner τ u := by
  cases τ
  · rfl
  funext z x
  simp only [axial_rhs,partner,↓reduceIte,axial_sourceW,axial_mult,Pi.mul_apply,sq,mul_assoc]

lemma axial_bound (τ : Bool) (hd : Strip.Valid M h) (hu : Unit u)
    (hm : ∀ z x, ‖FibreMultiplier.value M h z x‖ ≤ A) (hf : ∀ z x, ‖u z x‖ ≤ B) :
    rapidWave (axial_rhs τ M h u) ∧ waveNorm (axial_rhs τ M h u) ≤ A*B := by
  have ha : 0 ≤ A := (norm_nonneg _).trans (hm 0 0)
  have hb : 0 ≤ B := (norm_nonneg _).trans (hf 0 0)
  have hi : rapidWave (axial_mult M h u) := hd.axial_mult_rapid hu.rapid
  have hj := partner_rapid τ hu.rapid
  rw [axial_source_formula]
  refine ⟨mul_rapid hi hj,(product_norm (c := A*B) hi hj ?_).trans
    (mul_le_of_le_one_right (by positivity) (hu.partner_le τ))⟩
  intro z x
  exact factors (by rw [Complex.norm_real]; exact hm z x) (hf z x)

lemma axial_source_diff (τ : Bool) (hd : Strip.Valid M h) (hd' : Strip.Valid M' t)
    (hu : Unit u) (hw : Unit w)
    (hm : ∀ z x, Pair (FibreMultiplier.value M h z x) (FibreMultiplier.value M' t z x) δ A)
    (hf : ∀ z x, Pair (u z x) (w z x) δ B) :
    waveNorm (axial_rhs τ M' t w - axial_rhs τ M h u) ≤ (3*A*B)*|δ| := by
  have ha : 0 ≤ A := (norm_nonneg _).trans (hm 0 0).left
  have hb : 0 ≤ B := (norm_nonneg _).trans (hf 0 0).left
  let p := axial_mult M' t w - axial_mult M h u
  let q := axial_mult M' t (partner τ w - partner τ u)
  have hp : rapidWave p := sub_rapid (hd'.axial_mult_rapid hw.rapid) (hd.axial_mult_rapid hu.rapid)
  have hq : rapidWave q := hd'.axial_mult_rapid
    (sub_rapid (partner_rapid τ hw.rapid) (partner_rapid τ hu.rapid))
  have he : axial_rhs τ M' t w - axial_rhs τ M h u = p * partner τ u + q * w := by
    rw [axial_source_formula,axial_source_formula]
    funext z x
    simp only [p,q,axial_mult,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    ring
  have h₁ (z x : ℝ) : ‖p z x‖ ≤ (A*|δ|)*B+A*(B*|δ|) := by
    have h : p z x = ((FibreMultiplier.value M' t z x-FibreMultiplier.value M h z x : ℝ):ℂ)*w z x +
        (FibreMultiplier.value M h z x : ℂ)*(w z x-u z x) := by
      simp only [p,axial_mult,Pi.sub_apply,Complex.ofReal_sub]; ring
    rw [h]
    exact (norm_add_le ..).trans (add_le_add
      (factors (by rw [Complex.norm_real]; exact (hm z x).diff) (hf z x).right)
      (factors (by rw [Complex.norm_real]; exact (hm z x).left) (hf z x).diff))
  have h₂ (z x : ℝ) : ‖q z x‖ ≤ A*(B*|δ|) := by
    apply factors (by rw [Complex.norm_real]; exact (hm z x).right)
    cases τ
    · simpa only [partner,Bool.false_eq_true,↓reduceIte,Pi.sub_apply,Pi.star_apply,
        ← star_sub,norm_star] using (hf z x).diff
    exact (hf z x).diff
  rw [he]
  have hk := partner_rapid τ hu.rapid
  refine (Trial.wave_add (mul_rapid hp hk) (mul_rapid hq hw.rapid)).trans
    ((add_le_add (product_norm hp hk h₁) (product_norm hq hw.rapid h₂)).trans ?_)
  rw [hw.norm]
  refine (add_le_add (mul_le_of_le_one_right (by positivity) (hu.partner_le τ)) le_rfl).trans ?_
  exact le_of_eq (by ring)
include H₀
end Corner.PoleSource

-- Fibre-weighted version of Resonant.SpinMoment.Stable
namespace Corner.SpinMoment
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian Strip
open ModeCut (normE normE_sq)
open ModeProduct (solve moment)
open PoleSource (Pair Sources)
open PoleForm (Coercive cost cost_pos Difference)
open PoleInverse (Solution)
open Quartic (Gap Allowed)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {S : Scale} {u w : graph S.A} {f g : Wave} {Q : Op S}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
open SlowSource (axial_rhs partner)
open PoleGap (degree)
open SpinCenter (Values)
variable {ξ ζ : Wave}

lemma Stable.axial_value (H : Stable S v M m h t δ A B) (τ : Bool)
    (hf : Sources (axial_rhs τ M h ξ) (axial_rhs τ M t ζ) δ A) :
    h^16 * |moment v M t (degree τ m) (axial_rhs τ M t ζ) -
      moment v M h (degree τ m) (axial_rhs τ M h ξ)| ≤ loss S A B * |δ| := by
  apply difference H.data H.left.calibration H.left.valid H.right.valid H.scale.1 H.scale.2.1
    H.scale.2.2 H.costs.1 H.costs.2 H.lower H.upper _ _ hf (H.form τ)
  · cases τ
    · exact H.left.zero
    exact H.left.twice
  cases τ
  · exact H.right.zero
  exact H.right.twice

lemma axial_read_value (H : Allowed v M h m) (hf : rapidWave ξ) (he : AxialRealQuartic v M h m ξ a) :
    a = ModeProduct.axial_self v M h m ξ := by
  obtain ⟨hk,hw⟩ := Quartic.axial_sources H.valid hf
  exact (H.axial_real hf).unique he
    ⟨_,_,ModeProduct.paired H.calibration H.valid H.zero hk,
      ModeProduct.paired H.calibration H.valid H.twice hw,rfl⟩

lemma Stable.axial_quartic (H : Stable S v M m h t δ A B)
    (hf : ∀ τ, Sources (axial_rhs τ M h ξ) (axial_rhs τ M t ζ) δ A)
    (hξ : rapidWave ξ) (hζ : rapidWave ζ)
    (ha : AxialRealQuartic v M h m ξ a) (hb : AxialRealQuartic v M t m ζ b) :
    h^16 * |a-b| ≤ 6*loss S A B * |δ| := by
  have hu := H.axial_value false (hf _)
  have hw := H.axial_value true (hf _)
  simp only [axial_rhs,degree, Bool.false_eq_true,↓reduceIte] at hu hw
  rw [axial_read_value H.left hξ ha,axial_read_value H.right hζ hb,ModeProduct.axial_self,ModeProduct.axial_self,
    ← abs_of_nonneg (by positivity : 0 ≤ h^16),← abs_mul,abs_le]
  rw [← abs_of_nonneg (by positivity : 0 ≤ h^16),← abs_mul,abs_le] at hu hw
  constructor <;> linarith
end Corner.SpinMoment

-- Fibre-weighted version of Resonant.SpinMoment.Close
namespace Corner.SpinMoment
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian Strip
open ModeCut (normE normE_sq)
open ModeProduct (solve moment)
open PoleSource (Pair Sources)
open PoleForm (Coercive cost cost_pos Difference)
open PoleInverse (Solution)
open Quartic (Gap Allowed)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {S : Scale} {u w : graph S.A} {f g : Wave} {Q : Op S}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
open SlowSource (axial_rhs partner)
open PoleGap (degree)
open SpinCenter (AxialValues)
variable {ξ ζ : Wave}

def AxialSourceAt (M : Cylinder) (ψ : Traveling) (n m : ℕ) (h t A : ℝ) : Prop :=
  rapidWave (ψ h n m) ∧ rapidWave (ψ t n m) ∧ ∀ α β : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 →
    ∀ τ, Sources (axial_rhs τ M h (twoWave (ψ h n m) α β))
      (axial_rhs τ M t (twoWave (ψ t n m) α β)) (lag h t) A

lemma axial_close (G : Anchor R L N D W) (S : Scale)
    (ha : 0 < A) (hb : 0 < B)
    (hs : ∀ᶠ i in R.l, Stable S v M (D i) (R.h i) (W i) (lag (R.h i) (W i)) A B)
    (hf : ∀ᶠ i in R.l, AxialSourceAt M ψ (N i) (D i) (R.h i) (W i) A) :
    SpinCenter.AxialClose R v M ψ N D W := by
  intro K
  have hp := loss_pos S ha hb
  filter_upwards [hs,hf,R.pos,spend G (by positivity : 0 < 6*loss S A B) K]
    with i hi he hh hz α β hα hβ p q hp' hq
  exact le_of_mul_le_mul_left
    ((hi.axial_quartic (he.2.2 α β hα hβ) (Quartic.two he.1 α β) (Quartic.two he.2.1 α β)
      hp' hq).trans hz) (by positivity)
end Corner.SpinMoment

-- Fibre-weighted version of Resonant.SpinSource.Diff
namespace Corner.SpinSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
open Strip (Plane)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor across inside band)
open SpinMoment (lag)
open ShapeStrip (Block)
open SlowSource (axial_rhs partner)
open PoleSource (Pair Sources formula at_zero profile_bound gate_bound gate_off envelope controlled
  restore unit_of_frame)
open ShapeFrame (waves)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
  {P : Revolution} {G : Block v P} {x y z s : ℝ} {f g u w : Wave}
open Carrier (axial_mult factors product_norm)
open PoleSource (partner_rapid axial_source_formula)
variable {M' : Cylinder}

lemma axial_bound (τ : Bool) (hd : Strip.Valid M h) (hu : Bounded u)
    (hm : ∀ z x, ‖FibreMultiplier.value M h z x‖ ≤ A) (hf : ∀ z x, ‖u z x‖ ≤ B) :
    rapidWave (axial_rhs τ M h u) ∧ waveNorm (axial_rhs τ M h u) ≤ A*B*2 := by
  have ha : 0 ≤ A := (norm_nonneg _).trans (hm 0 0)
  have hb : 0 ≤ B := (norm_nonneg _).trans (hf 0 0)
  have hi : rapidWave (axial_mult M h u) := hd.axial_mult_rapid hu.rapid
  have hj := partner_rapid τ hu.rapid
  rw [axial_source_formula]
  refine ⟨mul_rapid hi hj,(product_norm (c := A*B) hi hj ?_).trans
    (mul_le_mul_of_nonneg_left (hu.partner_le τ) (by positivity))⟩
  intro z x
  exact factors (by rw [Complex.norm_real]; exact hm z x) (hf z x)

lemma axial_source_diff (τ : Bool) (hd : Strip.Valid M h) (hd' : Strip.Valid M' t)
    (hu : Bounded u) (hw : Bounded w)
    (hm : ∀ z x, Pair (FibreMultiplier.value M h z x) (FibreMultiplier.value M' t z x) δ A)
    (hf : ∀ z x, Pair (u z x) (w z x) δ B) :
    waveNorm (axial_rhs τ M' t w - axial_rhs τ M h u) ≤ (6*A*B)*|δ| := by
  have ha : 0 ≤ A := (norm_nonneg _).trans (hm 0 0).left
  have hb : 0 ≤ B := (norm_nonneg _).trans (hf 0 0).left
  let p := axial_mult M' t w - axial_mult M h u
  let q := axial_mult M' t (partner τ w - partner τ u)
  have hp : rapidWave p := sub_rapid (hd'.axial_mult_rapid hw.rapid) (hd.axial_mult_rapid hu.rapid)
  have hq : rapidWave q := hd'.axial_mult_rapid
    (sub_rapid (partner_rapid τ hw.rapid) (partner_rapid τ hu.rapid))
  have he : axial_rhs τ M' t w - axial_rhs τ M h u = p * partner τ u + q * w := by
    rw [axial_source_formula,axial_source_formula]
    funext z x
    simp only [p,q,axial_mult,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    ring
  have h₁ (z x : ℝ) : ‖p z x‖ ≤ (A*|δ|)*B+A*(B*|δ|) := by
    have h : p z x = ((FibreMultiplier.value M' t z x-FibreMultiplier.value M h z x : ℝ):ℂ)*w z x +
        (FibreMultiplier.value M h z x : ℂ)*(w z x-u z x) := by
      simp only [p,axial_mult,Pi.sub_apply,Complex.ofReal_sub]; ring
    rw [h]
    exact (norm_add_le ..).trans (add_le_add
      (factors (by rw [Complex.norm_real]; exact (hm z x).diff) (hf z x).right)
      (factors (by rw [Complex.norm_real]; exact (hm z x).left) (hf z x).diff))
  have h₂ (z x : ℝ) : ‖q z x‖ ≤ A*(B*|δ|) := by
    apply factors (by rw [Complex.norm_real]; exact (hm z x).right)
    cases τ
    · simpa only [partner,Bool.false_eq_true,↓reduceIte,Pi.sub_apply,Pi.star_apply,
        ← star_sub,norm_star] using (hf z x).diff
    exact (hf z x).diff
  rw [he]
  have hk := partner_rapid τ hu.rapid
  refine (Trial.wave_add (mul_rapid hp hk) (mul_rapid hq hw.rapid)).trans
    ((add_le_add (product_norm hp hk h₁) (product_norm hq hw.rapid h₂)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hu.partner_le τ) (by positivity))
    (mul_le_mul_of_nonneg_left hw.norm (by positivity))).trans ?_
  exact le_of_eq (by ring)
end Corner.SpinSource

-- Fibre-weighted version of Resonant.SpinSource.Close
namespace Corner.SpinSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
open Strip (Plane)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor across inside band)
open SpinMoment (lag)
open ShapeStrip (Block)
open SlowSource (axial_rhs partner)
open PoleSource (Pair Sources formula at_zero profile_bound gate_bound gate_off envelope controlled
  restore unit_of_frame)
open ShapeFrame (waves)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
  {P : Revolution} {G : Block v P} {x y z s : ℝ} {f g u w : Wave}

lemma axial_source_at (ha : 0 < A) (hb : 0 < B) (hi : Strip.Valid M h) (hj : Strip.Valid M t)
    (hm : ∀ z a, Pair (FibreMultiplier.value M h z a) (FibreMultiplier.value M t z a) (lag h t) A)
    (hu : PoleSource.Unit (ψ h n m)) (hw : PoleSource.Unit (ψ t n m))
    (he : ∀ z a, Pair (ψ h n m z a) (ψ t n m z a) (lag h t) B) :
    SpinMoment.AxialSourceAt M ψ n m h t (6*A*(2*B)) := by
  refine ⟨hu.rapid,hw.rapid,?_⟩
  intro α β hα hβ τ
  have hf := mix hα hβ he
  have h₁ := axial_bound τ hi (two hu hα hβ) (fun z a => (hm z a).left) (fun z a => (hf z a).left)
  have h₂ := axial_bound τ hj (two hw hα hβ) (fun z a => (hm z a).right) (fun z a => (hf z a).right)
  have ht : A*(2*B)*2 ≤ 6*A*(2*B) := by nlinarith
  exact ⟨h₁.1,h₂.1,h₁.2.trans ht,h₂.2.trans ht,
    axial_source_diff τ hi hj (two hu hα hβ) (two hw hα hβ) hm hf⟩
end Corner.SpinSource

-- Fibre-weighted version of Resonant.PoleTest.Ground
namespace Corner.PoleTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)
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
open PoleInverse (Solution vector amount energyLimit)
open PoleForm (main)
open PoleOrder (Bounded slopes leading)
open SlowSup (Controlled Estimates)
open ModeGap (Setting Track ScaleLimit)
open ModeLocal (Gaps Inverse)
open ModeSource (spin spin_rapid)
variable {U₀' W' : ι → Wave} {Z₀ : ι → ℤ}

def axial_test (v : Normal) (M : Cylinder) := tensor v.φ (Carrier.axial_weight M)

lemma axial_rapid (hv : Calibrated v) (hm : ModelSmooth M) : rapidWave (axial_test v M) :=
  Carrier.tensor_ok (radial hv) (Carrier.axial_nzero hm)

lemma axial_axial (hv : Calibrated v) (M : Cylinder) :
    ModeTrial.Axial v (1*v.a) 0 (axial_test v M) := by
  have he (z : ℝ) : Corner.A v.lower v.φ z + (1*v.a)*v.φ z = (0 : Line) z := by
    rw [hv.mode.2.2.2 z,Pi.zero_apply]
    ring
  have hu := ModeTrial.axial_radial (radial hv) M he
  rwa [show tensor 0 (Carrier.axial_weight M) = 0 by
    funext z w; simp [tensor,Meridian.axial]] at hu

lemma axial_projection (hv : Calibrated v) (hm : ModelSmooth M) :
    bracket (ModeProduct.axial_leading v M) (axial_test v M) ≠ 0 := by
  have he (x : ℝ) : ‖Carrier.axial_weight M x‖^2 = FibreMultiplier.leading M x ^ 2 := by
    rw [Carrier.axial_weight,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [ModeProduct.axial_leading,axial_test,Carrier.separated,Carrier.self he]
  have hp : (fun z => Carrier.forcingLine v z * v.φ z) = (fun z => v.φ z ^ 3) := by
    funext z; unfold Carrier.forcingLine; ring
  rw [hp]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Cubic.q_pos hv).ne')
    (Complex.ofReal_ne_zero.mpr (Quartic.axial_average_positive hm).ne')

theorem axial_incompatible [R.l.NeBot] (E : Estimates v S M) (hl : ScaleLimit R v M D₀ Z₀ 1)
    (hm : ModeProduct.AxialModel R v M Z₀ U₀') (hi : Inverse R v M D₀ U₀' W')
    (hw : Controlled R 0 W') : False := by
  have hg := axial_rapid E.cal E.smooth
  have hf : rapidWave (ModeProduct.axial_leading v M) :=
    Carrier.tensor_ok (Carrier.source_rapid E.cal) (Carrier.axial_nzero E.smooth)
  have ht := ModeTrial.limit E hl (axial_axial E.cal M) zero_rapid hg hm.center.control hw hi
  have hd := ModeTrial.vanishing (hm.error.pair (ModeTrial.shifted R Z₀ hg) (d := 3))
  have hb := ht.sub hd
  rw [sub_zero] at hb
  have he : Tendsto (fun _ : ι => bracket (ModeProduct.axial_leading v M) (axial_test v M)) R.l (𝓝 0) := by
    refine hb.congr' ?_
    filter_upwards [hm.center.control.rapid,hw.rapid] with i h₁ h₂
    rw [spin_zero,Quartic.bracket_zero h₂,sub_zero,
      SlowTrial.first_difference h₁ (spin_rapid hf _) (spin_rapid hg _),
      sub_sub_cancel,ModeTrial.spin_pair]
  exact axial_projection E.cal E.smooth (tendsto_nhds_unique tendsto_const_nhds he)
end Corner.PoleTest
