module
public import Resonant.PoleSource.Waves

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

open Meridian
open Carrier (mult factors product_norm)
open SlowSource (rhs partner)
variable {M' : Cylinder} {u w : Wave}

lemma partner_norm (τ : Bool) (u : Wave) (z x : ℝ) :
    ‖partner τ u z x‖ = ‖u z x‖ := by
  cases τ <;> simp [partner]

lemma partner_rapid (τ : Bool) (hu : rapidWave u) : rapidWave (partner τ u) := by
  cases τ
  · exact star_rapid hu
  exact hu

lemma Unit.partner_le (hu : Unit u) (τ : Bool) : waveNorm (partner τ u) ≤ 1 := by
  have he := Carrier.monotone_norm (c := 1) (partner_rapid τ hu.rapid) hu.rapid
    (fun z w => by rw [partner_norm,one_mul])
  rwa [one_mul,hu.norm] at he

lemma source_formula (τ : Bool) (M : Cylinder) (h : ℝ) (u : Wave) :
    rhs τ M h u = mult M h u * partner τ u := by
  cases τ
  · rfl
  funext z x
  simp only [rhs,partner,↓reduceIte,sourceW,mult,Pi.mul_apply,sq,mul_assoc]

lemma bound (τ : Bool) (hd : Strip.Valid M h) (hu : Unit u)
    (hm : ∀ z x, ‖multiplier M h z x‖ ≤ A) (hf : ∀ z x, ‖u z x‖ ≤ B) :
    rapidWave (rhs τ M h u) ∧ waveNorm (rhs τ M h u) ≤ A*B := by
  have ha : 0 ≤ A := (norm_nonneg _).trans (hm 0 0)
  have hb : 0 ≤ B := (norm_nonneg _).trans (hf 0 0)
  have hi : rapidWave (mult M h u) := hd.mult_rapid hu.rapid
  have hj := partner_rapid τ hu.rapid
  rw [source_formula]
  refine ⟨mul_rapid hi hj,(product_norm (c := A*B) hi hj ?_).trans
    (mul_le_of_le_one_right (by positivity) (hu.partner_le τ))⟩
  intro z x
  exact factors (by rw [Complex.norm_real]; exact hm z x) (hf z x)

lemma source_diff (τ : Bool) (hd : Strip.Valid M h) (hd' : Strip.Valid M' t)
    (hu : Unit u) (hw : Unit w)
    (hm : ∀ z x, Pair (multiplier M h z x) (multiplier M' t z x) δ A)
    (hf : ∀ z x, Pair (u z x) (w z x) δ B) :
    waveNorm (rhs τ M' t w - rhs τ M h u) ≤ (3*A*B)*|δ| := by
  have ha : 0 ≤ A := (norm_nonneg _).trans (hm 0 0).left
  have hb : 0 ≤ B := (norm_nonneg _).trans (hf 0 0).left
  let p := mult M' t w - mult M h u
  let q := mult M' t (partner τ w - partner τ u)
  have hp : rapidWave p := sub_rapid (hd'.mult_rapid hw.rapid) (hd.mult_rapid hu.rapid)
  have hq : rapidWave q := hd'.mult_rapid
    (sub_rapid (partner_rapid τ hw.rapid) (partner_rapid τ hu.rapid))
  have he : rhs τ M' t w - rhs τ M h u = p * partner τ u + q * w := by
    rw [source_formula,source_formula]
    funext z x
    simp only [p,q,mult,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    ring
  have h₁ (z x : ℝ) : ‖p z x‖ ≤ (A*|δ|)*B+A*(B*|δ|) := by
    have h : p z x = ((multiplier M' t z x-multiplier M h z x : ℝ):ℂ)*w z x +
        (multiplier M h z x : ℂ)*(w z x-u z x) := by
      simp only [p,mult,Pi.sub_apply,Complex.ofReal_sub]; ring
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

def force (G : Block v P) (τ : Bool) (x h : ℝ) (n m : ℕ) :=
  rhs τ (G.Y x) h (ShapeFrame.waves G x h n m)

structure Sources (u w : Wave) (δ C : ℝ) : Prop where
  left : rapidWave u
  right : rapidWave w
  first : waveNorm u ≤ C
  second : waveNorm w ≤ C
  diff : waveNorm (w-u) ≤ C*|δ|

include H₀
lemma allowed : ∀ᶠ i in R.l, Quartic.Allowed v (G.Y x) (R.h i) (D i) ∧
    Quartic.Allowed v (G.Y (Y i)) (T i) (D i) := by
  obtain ⟨_,_,_,_,he⟩ := H₀.graph
  exact he.mono fun _ hi => ⟨hi.2.1.allowed,hi.2.2.allowed⟩

theorem sources :
    ∃ C > 0, ∀ᶠ i in R.l, ∀ τ, Sources
      (force G τ x (R.h i) (N i) (D i))
      (force G τ (Y i) (T i) (N i) (D i)) (Y i-x) C := by
  obtain ⟨A,hA,ha⟩ := multiplier_pair H₀
  obtain ⟨B,hB,hb⟩ := waves_pair H₀
  refine ⟨3*A*B,by positivity,?_⟩
  filter_upwards [ha,hb,allowed H₀] with i hm hf he τ
  obtain ⟨hu,hw,hf⟩ := hf
  have hi := he.1.valid
  have hj := he.2.valid
  have h₁ := bound τ hi hu (fun z x => (hm z x).left) (fun z x => (hf z x).left)
  have h₂ := bound τ hj hw (fun z x => (hm z x).right) (fun z x => (hf z x).right)
  have ht : A*B ≤ 3*A*B := by nlinarith
  exact ⟨h₁.1,h₂.1,h₁.2.trans ht,h₂.2.trans ht,source_diff τ hi hj hu hw hm hf⟩

end Corner.PoleSource
