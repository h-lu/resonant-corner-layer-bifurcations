module
public import Resonant.Transversality.Sard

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


def stage (B : Base N) (D K : Set (E N)) (r k b R : ℝ) :=
  {p | ∃ hp : p ∈ CollarMeans B.d D r, good k b R (interior K) (restricted B hp.1)}

lemma open_stage (hR : 0 < R) (hp : p ∈ stage B D K r k b R) :
    ∃ n : ℕ, ∃ ε > 0, ∀ g ∈ CollarMeans B.d D r, Close B.d n ε g p → g ∈ stage B D K r k b R := by
  obtain ⟨hp,hg⟩ := hp
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp (open_good B k b hR (interior K)) _ hg
  refine ⟨0,δ,hδ,fun g hg' hc => ⟨hg',hs ?_⟩⟩
  exact close_dist hδ (fun _ hx => (hg'.1 _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => (hp.1 _ hx).continuousAt.continuousWithinAt) hc

set_option synthInstance.maxHeartbeats 90000 in
lemma translate (hp : Smooth B.d.closed p) (c : Jets B K n) :
    ∃ f, ∃ hf : Smooth B.d.closed f, EqOn f p (B.d.closed \ K) ∧
      restricted B hp + forget B K n c = restricted B hf ∧
      ∀ ε : ℝ, ‖c‖ < ε → Close B.d n ε f p := by
  obtain ⟨g,hg,hg',he⟩ := c.2
  have hz : restricted B hg = forget B K n c := congrArg Prod.fst he
  refine ⟨p+g,fun x hx => (hp x hx).add (hg x hx),fun x hx => by simp [hg' hx],?_,?_⟩
  · rw [← hz]
    rfl
  intro ε hε j hj x hx
  rw [add_sub_cancel_left]
  let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have h : ‖graph B n hg‖ < ε := he.symm ▸ (show ‖c.val‖ < ε from hε)
  exact lt_of_le_of_lt ((((graph B n hg).2 i).norm_coe_le_norm ⟨x,hx⟩).trans
    ((norm_le_pi_norm (graph B n hg).2 i).trans (norm_snd_le (graph B n hg)))) h

set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 1100000 in
lemma dense_stage (hU : Room B (interior K)) (hK : K ⊆ B.d.tube D (Icc 0 r)) (k b : ℝ)
    (hR : 0 < R) (hp : p ∈ CollarMeans B.d D r) (n : ℕ) (hε : 0 < ε) :
    ∃ f ∈ stage B D K r k b R, Close B.d n ε f p := by
  have hz (c : Jets B K n) : smoothValue (restricted B hp.1 + forget B K n c) := by
    obtain ⟨f,hf,_,h,_⟩ := translate hp.1 c
    exact ⟨f,hf,h⟩
  obtain ⟨c,hc,hc'⟩ := dense_good hU (Z := Jets B K n) (π := forget B K n)
    (covers_forget B K n) hz k b hR hε
  obtain ⟨f,hf,he,he',hd⟩ := translate hp.1 c
  rw [he'] at hc
  refine ⟨f,⟨⟨hf,?_⟩,hc⟩,hd ε hc'⟩
  exact fun x hx => (he ⟨hx.1,fun h => hx.2 (hK h)⟩).trans (hp.2 hx)

end Corner.Transversality
