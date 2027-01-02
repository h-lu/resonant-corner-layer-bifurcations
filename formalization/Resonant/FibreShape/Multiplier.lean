module
public import Resonant.FibreShape.Path
public import Resonant.FibreShape.Height
public import Resonant.PoleSource.Mean
public import Resonant.PoleSource.Multiplier

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.PoleSource.Mean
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
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open ShapeSpeed (path)
open PolePath
open Strip (Plane)
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
include H₀ in

lemma axial_rectangle :
    ∃ A > 0, ∀ᶠ i in R.l, ∀ (F : Plane → Z) (C : ℝ), 0 ≤ C →
      (∀ z ∈ uIcc x (Y i), ∀ h ∈ uIcc (R.h i) (T i), Slope F (z,h) C) →
      ‖F (Y i,T i) - F (x,R.h i)‖ ≤ A*C*|Y i-x| := by
  have hx := axial_xpos H₀
  obtain ⟨B,hB,hb⟩ := axial_difference H₀
  refine ⟨2/x + 2*B,by positivity,?_⟩
  filter_upwards [hb,R.pos,axial_inside_height H₀,(axial_near H₀).eventually
    (le_mem_nhds (show x/2 < x by linarith))] with i hi hh ht hy F C hc hf
  have ht' := segment (f := fun t => F (Y i,t)) hc (half_pos hh)
    (fun z hz => (ht z hz).1) (fun z hz => hf _ right_mem_uIcc _ hz true)
  have hx' := segment (f := fun z => F (z,R.h i)) hc (half_pos hx)
    (fun _ hz => (le_min (by linarith) hy).trans hz.1)
    (fun z hz => hf _ hz _ left_mem_uIcc false)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F (Y i,R.h i)) _).trans
    ((add_le_add (ht'.trans (mul_le_mul_of_nonneg_left hi (by positivity))) hx').trans ?_)
  apply le_of_eq
  field_simp
  ring
variable {Φ Ψ : Plane → Z} {p : Plane}
end Corner.PoleSource

-- Fibre-weighted version of Resonant.PoleSource.Multiplier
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
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open ShapeSpeed (path)
open PolePath
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Strip (Plane)
open ShapeSlide (slide)

def axial_coeff (G : AxialBlock v P) (z w : ℝ) (p : Plane) :=
  FibreMultiplier.value (G.Y p.1) p.2 z w

lemma axial_formula (G : AxialBlock v P) (z w : ℝ) :
    axial_coeff G z w = fun q => (1-gate z q)*slide (FibreShape.factor P) q (0,w) +
      gate z q*slide (FibreShape.factor P) q (z,w) := by
  funext q
  simp only [axial_coeff,FibreMultiplier.value,FibreMultiplier.leading,Nzero,slide,mul_zero,
    FibreShape.factor_value G,Strip.Frame.zero_b]
  rw [mul_comm q.2 ((G.Y q.1).a w),mul_assoc ((G.Y q.1).a w),mul_assoc (switch _ _ _)]
  rfl

lemma axial_at_zero (G : AxialBlock v P) (w : ℝ) : axial_coeff G 0 w = fun q => slide (FibreShape.factor P) q (0,w) := by
  rw [axial_formula]; funext q; ring
include H₀

lemma axial_domain : ShapeSlide.Domain P.I K :=
  ⟨G.family.1,ShapeExpansion.interval_compact (axial_interval H₀),
   fun _ hk => G.inside (interior_subset (axial_inside H₀ hk))⟩

lemma axial_coefficient :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ z w, Control (axial_coeff G z w) (ρ,h) C := by
  have hd := axial_domain H₀
  obtain ⟨A,hA,ha⟩ := FibreShape.profile_bound hd G.family
  obtain ⟨B,hB,hb⟩ := gate_bound (ShapeAngle.frame G.family (hd.inside H₀.mem)) rfl
  refine ⟨((1+B)*A + (1+B)*A) + (B*A+B*A),by positivity,?_⟩
  filter_upwards [ha,hb,self_mem_nhdsWithin,Strip.log_pos] with h he hf hh hl ρ hr z w
  have hz : Strip.InBand h (0,w) := by simp only [Strip.InBand,abs_zero]; positivity
  have hi (u : ℝ) (hu : Strip.InBand h (u,w)) :
      Control (axial_coeff G u w) (ρ,h) (((1+B)*A + (1+B)*A) + (B*A+B*A)) := by
    rw [axial_formula]
    have hg := hf ρ u hu
    exact (hg.one_sub.mul (he ρ hr _ hz)).add (hg.mul (he ρ hr _ hu))
  by_cases hu : Strip.InBand h (z,w)
  · exact hi z hu
  apply (hi 0 hz).congr
  rw [axial_at_zero,axial_formula]
  filter_upwards [gate_off hh hl (lt_of_not_ge hu) ρ] with q hq
  simp [hq]

lemma axial_small {H : ℝ → Prop} (hh : ∀ᶠ h in 𝓝[>] (0:ℝ), H h) :
    ∀ᶠ i in R.l, ∀ h ∈ uIcc (R.h i) (T i), H h := by
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  filter_upwards [axial_inside_height H₀,R.pos,R.zero.eventually
    (gt_mem_nhds (half_pos ha))] with i hi ht hu h hh
  obtain ⟨hl,hr⟩ := hi h hh
  exact he ⟨(half_pos ht).trans_le hl,by linarith⟩
omit H₀
include H₀

lemma axial_compare {Φ : ι → ℝ → ℝ → Plane → Z}
    (hc : 0 < C)
    (hb : ∀ᶠ i in R.l, ∀ r ∈ uIcc x (Y i), ∀ h ∈ uIcc (R.h i) (T i),
      ∀ z w, Control (Φ i z w) (r,h) C) :
    ∃ A > 0, ∀ᶠ i in R.l, ∀ z w,
      Pair (Φ i z w (x,R.h i)) (Φ i z w (Y i,T i)) (Y i-x) A := by
  obtain ⟨A,hA,ha⟩ := axial_rectangle (Z := Z) H₀
  refine ⟨C+A*C,by positivity,?_⟩
  filter_upwards [ha,hb] with i hi he z w
  have ht : C ≤ C+A*C := le_add_of_nonneg_right (by positivity)
  refine ⟨(he _ left_mem_uIcc _ left_mem_uIcc z w).val.trans ht,
    (he _ right_mem_uIcc _ right_mem_uIcc z w).val.trans ht,?_⟩
  exact (hi _ C hc.le (fun r hr h hh => (he r hr h hh z w).slope)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc.le) (abs_nonneg _))

lemma axial_multiplier_pair :
    ∃ A > 0, ∀ᶠ i in R.l, ∀ z w,
      Pair (FibreMultiplier.value (G.Y x) (R.h i) z w) (FibreMultiplier.value (G.Y (Y i)) (T i) z w) (Y i-x) A := by
  obtain ⟨C,hC,hb⟩ := axial_coefficient H₀
  apply axial_compare (Φ := fun _ => axial_coeff G) H₀ hC
  filter_upwards [axial_small H₀ hb,axial_stage H₀] with i hi he r hr h hh
  exact hi h hh r (he hr)
end Corner.PoleSource
