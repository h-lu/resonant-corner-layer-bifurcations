module
public import Resonant.PoleInverse.Endpoints

@[expose] public noncomputable section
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

def Bounded (R : Regime ι) (X : ι → ℝ) :=
  ∃ C > 0, ∀ᶠ i in R.l, |X i| ≤ C

def Lower (R : Regime ι) (E X : ι → ℝ) :=
  ∀ ε > 0, ∃ C > 0, ∀ᶠ i in R.l, |X i| ≤ ε * E i ^ 2 + C

lemma Bounded.congr (hx : Bounded R X) (he : ∀ᶠ i in R.l, Y i = X i) : Bounded R Y := by
  obtain ⟨C,hC,hc⟩ := hx
  exact ⟨C,hC,(hc.and he).mono fun _ hi => hi.2.symm ▸ hi.1⟩

lemma Bounded.add (hx : Bounded R X) (hy : Bounded R Y) :
    Bounded R (fun i => X i + Y i) := by
  obtain ⟨A,hA,ha⟩ := hx
  obtain ⟨B,hB,hb⟩ := hy
  exact ⟨A+B,by positivity,(ha.and hb).mono fun _ hi =>
    (abs_add_le ..).trans (add_le_add hi.1 hi.2)⟩

lemma Bounded.scale (hx : Bounded R X) (a : ℝ) : Bounded R (fun i => a * X i) := by
  obtain ⟨A,hA,ha⟩ := hx
  refine ⟨|a| * A+1,by positivity,?_⟩
  filter_upwards [ha] with i hi
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)

lemma Bounded.sub (hx : Bounded R X) (hy : Bounded R Y) :
    Bounded R (fun i => X i - Y i) :=
  (hx.add (hy.scale (-1))).congr (Eventually.of_forall fun _ => by ring)

lemma Bounded.lower (hx : Bounded R X) (E : ι → ℝ) : Lower R E X := by
  obtain ⟨A,hA,ha⟩ := hx
  exact fun _ he => ⟨A,hA,ha.mono fun _ hi =>
    hi.trans (le_add_of_nonneg_left (by positivity))⟩

lemma Lower.mono (hx : Lower R E₀ X) (he : ∀ᶠ i in R.l, |Y i| ≤ |X i|) :
    Lower R E₀ Y := by
  intro ε hε
  obtain ⟨C,hC,hc⟩ := hx ε hε
  exact ⟨C,hC,(hc.and he).mono fun _ hi => hi.2.trans hi.1⟩

lemma Lower.congr (hx : Lower R E₀ X) (he : ∀ᶠ i in R.l, Y i = X i) :
    Lower R E₀ Y := hx.mono (he.mono fun _ hi => (congrArg abs hi).le)

lemma Lower.add (hx : Lower R E₀ X) (hy : Lower R E₀ Y) :
    Lower R E₀ (fun i => X i + Y i) := by
  intro ε hε
  obtain ⟨A,hA,ha⟩ := hx _ (half_pos hε)
  obtain ⟨B,hB,hb⟩ := hy _ (half_pos hε)
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb] with i hi hj
  exact (abs_add_le ..).trans ((add_le_add hi hj).trans_eq (by ring))

lemma Lower.scale (hx : Lower R E₀ X) (a : ℝ) :
    Lower R E₀ (fun i => a * X i) := by
  intro ε hε
  have hp : 0 < |a|+1 := by positivity
  obtain ⟨C,hC,hc⟩ := hx _ (div_pos hε hp)
  refine ⟨(|a|+1)*C,by positivity,?_⟩
  filter_upwards [hc] with i hi
  rw [abs_mul]
  exact (mul_le_mul (lt_add_one _).le hi (abs_nonneg _) hp.le).trans_eq
    (by rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hp.ne'])

lemma Lower.sub (hx : Lower R E₀ X) (hy : Lower R E₀ Y) :
    Lower R E₀ (fun i => X i - Y i) :=
  (hx.add (hy.scale (-1))).congr (Eventually.of_forall fun _ => by ring)

lemma Lower.of_scale (hx : Lower R E₀ (fun i => a * X i)) (ha : a ≠ 0) :
    Lower R E₀ X :=
  (hx.scale a⁻¹).congr (Eventually.of_forall fun _ => (inv_mul_cancel_left₀ ha _).symm)

lemma Lower.bounded (hx : Lower R E₀ X) (he : Bounded R E₀) : Bounded R X := by
  obtain ⟨A,hA,ha⟩ := hx 1 one_pos
  obtain ⟨B,hB,hb⟩ := he
  refine ⟨1*B^2+A,by positivity,?_⟩
  filter_upwards [ha,hb] with i hi hj
  exact hi.trans (by rw [← sq_abs]; gcongr)

lemma Lower.square (hx : Lower R E₀ (fun i => E₀ i^2)) : Bounded R E₀ := by
  obtain ⟨A,hA,ha⟩ := hx (1/2) (by norm_num)
  refine ⟨A+1,by positivity,?_⟩
  filter_upwards [ha] with i hi
  rw [abs_of_nonneg (sq_nonneg _)] at hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith

end Corner.PoleOrder
