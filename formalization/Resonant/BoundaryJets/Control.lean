module
public import Resonant.Coast.System
public import Resonant.Coast.Weight
public import Resonant.Smooth.Gain
public import Resonant.Zoom.Physical

@[expose] public noncomputable section
namespace Corner.BoundaryJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open Coast Mobile
variable {B : ℕ → Data N} {P Q F : ℕ → E N → E N} {Φ : E N → E N}
  {X : ℕ → E N} {Y W Z : ℕ → Field N} {b : Bool} {m l : ℕ}
  {M : Motion atTop B d P Q}

/-- The true case records uniform convergence to zero on the moving closures.
The false case records an eventual uniform bound. -/
def Control (B : ℕ → Data N) (b : Bool) (Y : ℕ → Field N) : Prop :=
  if b then ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ x ∈ (B i).closed, |Y i x| ≤ ε
  else ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ x ∈ (B i).closed, |Y i x| ≤ C

namespace Control

lemma zero (B : ℕ → Data N) (b : Bool) : Control B b 0 := by
  have h : Control B true 0 := fun ε he => Eventually.of_forall fun _ _ _ => by simpa using he.le
  cases b
  · exact ⟨1,one_pos,h 1 one_pos⟩
  exact h

lemma weaken (h : Control B b Y) : Control B false Y := by
  cases b
  · exact h
  exact ⟨1,one_pos,h 1 one_pos⟩

lemma le (h : Control B b Y) (he : ∀ᶠ i in atTop, ∀ x ∈ (B i).closed, |W i x| ≤ |Y i x|) :
    Control B b W := by
  cases b
  · obtain ⟨C,hC,h⟩ := (show ∃ C > (0:ℝ), _ from h)
    exact ⟨C,hC,(he.and h).mono fun _ hi _ hx => (hi.1 _ hx).trans (hi.2 _ hx)⟩
  exact fun ε hε => (he.and (h ε hε)).mono fun _ hi _ hx => (hi.1 _ hx).trans (hi.2 _ hx)

lemma add (h : Control B b Y) (g : Control B b W) : Control B b (Y+W) := by
  cases b
  · obtain ⟨C,hC,h⟩ := (show ∃ C > (0:ℝ), _ from h)
    obtain ⟨K,hK,g⟩ := (show ∃ K > (0:ℝ), _ from g)
    exact ⟨C+K,by positivity,(h.and g).mono fun _ hi _ hx =>
      (abs_add_le ..).trans (add_le_add (hi.1 _ hx) (hi.2 _ hx))⟩
  intro ε hε
  filter_upwards [h _ (half_pos hε),g _ (half_pos hε)] with i hi hj x hx
  exact (abs_add_le ..).trans ((add_le_add (hi _ hx) (hj _ hx)).trans_eq (add_halves _))

lemma mul (h : Control B b Y) (g : Control B false W) : Control B b (Y*W) := by
  obtain ⟨K,hK,g⟩ := (show ∃ K > (0:ℝ), _ from g)
  cases b
  · obtain ⟨C,hC,h⟩ := (show ∃ C > (0:ℝ), _ from h)
    refine ⟨C*K,by positivity,?_⟩
    filter_upwards [h,g] with i hi hj x hx
    rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
    exact mul_le_mul (hi _ hx) (hj _ hx) (abs_nonneg _) hC.le
  intro ε hε
  filter_upwards [h (ε/K) (by positivity),g] with i hi hj x hx
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
  exact (mul_le_mul (hi _ hx) (hj _ hx) (abs_nonneg _) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hK.ne')

lemma constant (B : ℕ → Data N) (c : ℝ) : Control B false (fun _ _ => c) :=
  ⟨|c|+1,by positivity,Eventually.of_forall fun _ _ _ => le_add_of_nonneg_right zero_le_one⟩

lemma sum {ι : Type} (s : Finset ι) {F : ι → ℕ → Field N} (h : ∀ j ∈ s, Control B b (F j)) :
    Control B b (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero B b
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h _ (by simp [hj]))

lemma along {σ : ℕ → ℕ} (h : Control B true Y) (hσ : Tendsto σ atTop atTop)
    (hx : ∀ i, X i ∈ (B (σ i)).closed) : Tendsto (fun i => Y (σ i) (X i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hσ.eventually (h _ (half_pos he))] with i hi
  rw [Real.dist_eq,sub_zero]
  exact (hi _ (hx i)).trans_lt (half_lt_self he)

end Control

end Corner.BoundaryJets
