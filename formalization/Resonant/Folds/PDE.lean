module
public import Resonant.Folds.Map

/-! Equivalence to the Neumann equation on the frozen physical
domain, including the sign and scaling of the gap. -/
public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}

lemma close_eq (hc : ContinuousOn f B.d.closed) (u : X B)
    (he : ∀ x : B.d.closed, (x : E N) ∈ B.d.Ω → f x = u x) :
    ∀ x : B.d.closed, f x = u x := by
  have h : Same B.d f (extn u) := by
    apply eq_closed B.ok hc (extn_cont u)
    filter_upwards [ae_restrict_mem B.ok.isOpen.measurableSet] with x hx
    rw [extn_eq u (subset_closure hx)]
    exact he ⟨x,subset_closure hx⟩ hx
  intro x
  simpa using h x.2

lemma classical_eq_open (ha : 0 < a) (hf : ClassicalField B.d f)
    (hu : ∀ x : B.d.closed, f x = u x)
    (he : ∀ x : B.d.closed, (x : E N) ∈ B.d.Ω → a*(f x-Lap f x) = v x) :
    a • u = S B v :=
  classical_eq ha hf hu (close_eq
    (continuousOn_const.mul ((classical_cont hf).sub (lap_cont hf.1))) v he)

lemma to_eqn (hg : Smooth B.d.closed g) (hs : Solves (B.d.perturb g) h f)
    (hu : ∀ x : B.d.closed, f x = u x) :
    eqn (h^3) u (restricted B hg) = 0 := by
  rw [eqn,sub_eq_zero]
  apply classical_eq_open (pow_pos hs.1 3) hs.2.1 hu
  intro x hx
  have he := hs.2.2 _ hx
  change -(h^3)*Lap f x+(f x-B.d.p x)^2-(B.d.q x + g x)^2 = 0 at he
  rw [rhs_apply,restricted_apply,← hu]
  linarith

lemma to_solution (hh : 0 < h) (hg : Smooth B.d.closed g)
    (he : eqn (h^3) u (restricted B hg) = 0) :
    ∃ f, Solves (B.d.perturb g) h f ∧ ∀ x : B.d.closed, f x = u x := by
  rw [eqn,sub_eq_zero] at he
  obtain ⟨w,hw,hw'⟩ := first_rep (pow_pos hh _) he
  let F := fun x => h^3*w x + (B.d.q x + g x)^2 - (w x-B.d.p x)^2
  have hF : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 F x := by
    intro x hx
    have hm := (B.ok.mean_smooth _ hx).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    have hq := (B.ok.gap_smooth _ hx).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    have hg' := (hg _ hx).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    exact ((contDiffAt_const.mul hw.contDiffAt).add ((hq.add hg').pow 2)).sub
      ((hw.contDiffAt.sub hm).pow 2)
  obtain ⟨f,hf,hf',hp⟩ := second_rep (pow_pos hh _) he hF
    (fun x => by simp only [F,rhs_apply,restricted_apply,hw'])
  refine ⟨f,⟨hh,hf,?_⟩,hf'⟩
  intro x hx
  let y : B.d.closed := ⟨x,subset_closure hx⟩
  have ha := hp y
  rw [rhs_apply,restricted_apply,← hf'] at ha
  change -(h^3)*Lap f y+(f y-B.d.p y)^2-(B.d.q y + g y)^2 = 0
  linarith only [ha]

lemma D_classical (u : X B) (hf : ClassicalField B.d f)
    (hu : ∀ x : B.d.closed, f x = u x) :
    D u = S B (res B (f := -Lap f) (lap_cont hf.1).neg) := by
  have h := S_original B hf (u + res B (f := -Lap f) (lap_cont hf.1).neg)
    (fun x => by simp [hu,sub_eq_add_neg])
  have hu' : res B (classical_cont hf) = u := by ext x; exact hu x
  rw [hu',map_add] at h
  rw [D,← sub_eq_of_eq_add' h.symm]

lemma sol_classical (hs : Solves (B.d.perturb g) h f) : ClassicalField B.d f := hs.2.1

lemma res_solution (B : Base N) (hg : Smooth B.d.closed g) (hs : Solves (B.d.perturb g) h f) :
    eqn (h^3) (res B (classical_cont (sol_classical hs))) (restricted B hg) = 0 :=
  to_eqn hg hs (fun _ => rfl)

end Corner.Folds
