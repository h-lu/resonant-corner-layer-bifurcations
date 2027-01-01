module
public import Resonant.Transversality.Lift

@[expose] public noncomputable section
namespace Corner.Transversality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y : E N} {D K U : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b k h r s t R C ε : ℝ} {u v w z : X B} {H : ℕ → ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {π : Z →L[ℝ] X B} {c : Z}


section
variable {A : Set (Field N)} {P Q : Field N → Prop}

lemma mono (h : Generic d A P) (h' : ∀ p ∈ A, P p → Q p) : Generic d A Q := by
  obtain ⟨G,hG,he⟩ := h
  exact ⟨G,hG,fun p hp h => h' p hp (he p hp h)⟩

lemma every {F : ℕ → Field N → Prop} (h : ∀ i, Generic d A (F i)) :
    Generic d A (fun p => ∀ i, F i p) := by
  choose G hG hF using h
  refine ⟨fun i => G (Nat.unpair i).1 (Nat.unpair i).2,fun _ => hG _ _,?_⟩
  exact fun p hp hall i => hF i p hp (fun j => by simpa using hall (Nat.pair i j))

lemma both (h : Generic d A P) (h' : Generic d A Q) :
    Generic d A (fun p => P p ∧ Q p) := by
  let F := fun i : ℕ => if i = 0 then P else Q
  have hall (i : ℕ) : Generic d A (F i) := by unfold F; split <;> assumption
  exact mono (every hall) fun p _ hp => ⟨by simpa [F] using hp 0,by simpa [F] using hp 1⟩

end

def separated (U : Set (E N)) (u z : X B) :=
  ∃ ε > 0, ∀ x : B.d.closed, ↑x ∈ U → ε ≤ (u-z) x

def all (k b : ℝ) (U : Set (E N)) (z : X B) :=
  ∀ t : ℝ, 0 < t → 0 < k*t+b → ∀ u, equation (k*t+b) u z = 0 →
    separated U u z → Function.Surjective (diff k b z (u,t))

lemma all_of_good (hg : ∀ i, good k b (radius i) U z) : all k b U z := by
  intro t ht ha u he hs
  obtain ⟨δ,hδ,hx⟩ := hs
  have h : Tendsto radius atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨i,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ((h.eventually (eventually_ge_atTop t⁻¹)).and
    ((h.eventually (eventually_ge_atTop t)).and
      ((h.eventually (eventually_ge_atTop (k*t+b)⁻¹)).and
        ((h.eventually (eventually_ge_atTop (k*t+b))).and
          ((h.eventually (eventually_ge_atTop ‖u‖)).and
            (h.eventually (eventually_ge_atTop δ⁻¹))))))).exists
  exact hg i _ ⟨⟨(inv_le_comm₀ (radius_pos i) ht).mpr h₁,h₂⟩,
    ⟨(inv_le_comm₀ (radius_pos i) ha).mpr h₃,h₄⟩,h₅,
    fun x h' => ((inv_le_comm₀ (radius_pos i) hδ).mpr h₆).trans (hx x h'),he⟩

theorem generic_all (hU : Room B (interior K)) (hK : K ⊆ B.d.tube D (Icc 0 r))
    (k b : ℝ) : Generic B.d (CollarMeans B.d D r)
      (fun p => ∀ hp : Smooth B.d.closed p, all k b (interior K) (restricted B hp)) := by
  refine ⟨fun i => stage B D K r k b (radius i),fun i =>
    ⟨fun _ h => h.choose,fun _ => open_stage (radius_pos i),
      fun _ hp n _ => dense_stage hU hK k b (radius_pos i) hp n⟩,?_⟩
  exact fun p hp hs hp' => all_of_good fun i => (hs i).choose_spec

def regularMeans (B : Base N) (U : Set (E N)) (H : ℕ → ℝ) (p : Field N) :=
  ∀ hp : Smooth B.d.closed p, all 1 0 U (restricted B hp) ∧
    ∀ i, all 0 ((H i)^3) U (restricted B hp)

theorem generic_surjective (hU : Room B (interior K)) (hK : K ⊆ B.d.tube D (Icc 0 r))
    (H : ℕ → ℝ) :
    Generic B.d (CollarMeans B.d D r) (regularMeans B (interior K) H) :=
  mono (both (generic_all hU hK 1 0)
    (every (fun i => generic_all hU hK 0 ((H i)^3))))
    fun _ _ h hp => ⟨h.1 hp,fun i => h.2 i hp⟩

end Corner.Transversality
