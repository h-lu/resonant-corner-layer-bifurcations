module
public import Resonant.PoleSource.Gate

@[expose] public noncomputable section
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

open ShapeSlide (slide)
def coeff (G : Block v P) (z w : ℝ) (p : Plane) :=
  multiplier (G.Y p.1) p.2 z w

lemma formula (G : Block v P) (z w : ℝ) :
    coeff G z w = fun q => (1-gate z q)*slide (factor P) q (0,w) +
      gate z q*slide (factor P) q (z,w) := by
  funext q
  simp only [coeff,multiplier,Nzero,slide,mul_zero,factor_value G,Strip.Frame.zero_b]
  rw [mul_comm q.2 ((G.Y q.1).a w),mul_assoc ((G.Y q.1).a w),mul_div_assoc (switch _ _ _)]
  rfl

lemma at_zero (G : Block v P) (w : ℝ) : coeff G 0 w = fun q => slide (factor P) q (0,w) := by
  rw [formula]; funext q; ring

include H₀
lemma domain : ShapeSlide.Domain P.I K :=
  ⟨G.family.1,ShapeExpansion.interval_compact (interval H₀),
   fun _ hk => G.inside (interior_subset (inside H₀ hk))⟩

lemma coefficient :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ z w, Control (coeff G z w) (ρ,h) C := by
  have hd := domain H₀
  obtain ⟨A,hA,ha⟩ := profile_bound hd G.family
  obtain ⟨B,hB,hb⟩ := gate_bound (ShapeAngle.frame G.family (hd.inside H₀.mem)) rfl
  refine ⟨((1+B)*A + (1+B)*A) + (B*A+B*A),by positivity,?_⟩
  filter_upwards [ha,hb,self_mem_nhdsWithin,Strip.log_pos] with h he hf hh hl ρ hr z w
  have hz : Strip.InBand h (0,w) := by simp only [Strip.InBand,abs_zero]; positivity
  have hi (u : ℝ) (hu : Strip.InBand h (u,w)) :
      Control (coeff G u w) (ρ,h) (((1+B)*A + (1+B)*A) + (B*A+B*A)) := by
    rw [formula]
    have hg := hf ρ u hu
    exact (hg.one_sub.mul (he ρ hr _ hz)).add (hg.mul (he ρ hr _ hu))
  by_cases hu : Strip.InBand h (z,w)
  · exact hi z hu
  apply (hi 0 hz).congr
  rw [at_zero,formula]
  filter_upwards [gate_off hh hl (lt_of_not_ge hu) ρ] with q hq
  simp [hq]

lemma small {H : ℝ → Prop} (hh : ∀ᶠ h in 𝓝[>] (0:ℝ), H h) :
    ∀ᶠ i in R.l, ∀ h ∈ uIcc (R.h i) (T i), H h := by
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  filter_upwards [inside_height H₀,R.pos,R.zero.eventually
    (gt_mem_nhds (half_pos ha))] with i hi ht hu h hh
  obtain ⟨hl,hr⟩ := hi h hh
  exact he ⟨(half_pos ht).trans_le hl,by linarith⟩

omit H₀
structure Pair (a b : Z) (δ C : ℝ) : Prop where
  left : ‖a‖ ≤ C
  right : ‖b‖ ≤ C
  diff : ‖b-a‖ ≤ C*|δ|

include H₀
lemma compare {Φ : ι → ℝ → ℝ → Plane → Z}
    (hc : 0 < C)
    (hb : ∀ᶠ i in R.l, ∀ r ∈ uIcc x (Y i), ∀ h ∈ uIcc (R.h i) (T i),
      ∀ z w, Control (Φ i z w) (r,h) C) :
    ∃ A > 0, ∀ᶠ i in R.l, ∀ z w,
      Pair (Φ i z w (x,R.h i)) (Φ i z w (Y i,T i)) (Y i-x) A := by
  obtain ⟨A,hA,ha⟩ := rectangle (Z := Z) H₀
  refine ⟨C+A*C,by positivity,?_⟩
  filter_upwards [ha,hb] with i hi he z w
  have ht : C ≤ C+A*C := le_add_of_nonneg_right (by positivity)
  refine ⟨(he _ left_mem_uIcc _ left_mem_uIcc z w).val.trans ht,
    (he _ right_mem_uIcc _ right_mem_uIcc z w).val.trans ht,?_⟩
  exact (hi _ C hc.le (fun r hr h hh => (he r hr h hh z w).slope)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc.le) (abs_nonneg _))

lemma multiplier_pair :
    ∃ A > 0, ∀ᶠ i in R.l, ∀ z w,
      Pair (multiplier (G.Y x) (R.h i) z w) (multiplier (G.Y (Y i)) (T i) z w) (Y i-x) A := by
  obtain ⟨C,hC,hb⟩ := coefficient H₀
  apply compare (Φ := fun _ => coeff G) H₀ hC
  filter_upwards [small H₀ hb,stage H₀] with i hi he r hr h hh
  exact hi h hh r (he hr)

end Corner.PoleSource
