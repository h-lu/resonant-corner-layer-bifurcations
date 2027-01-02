module
public import Resonant.Outside.Mass

/-! The uniform cubic budget bounds the size of any separated
collection of points where the second solution has small displacement. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {D B θ r : ℝ} {M : ℕ}
variable {k : ℕ}

def Many (d : Data N) (h c : ℝ) (u : Field N) (k : ℕ) :=
  ∃ f : Fin k → E N, (∀ i, closedBall (f i) h ⊆ d.Ω) ∧
    (∀ i, u (f i)-d.p (f i) ≤ c/2*h) ∧ ∀ i j, i ≠ j → 2*h ≤ dist (f i) (f j)

lemma Pair.budget (hd : Geometry d) (s : Pair d h c C D U v)
    (hm : Member d B M θ h (U-v)) (hR : 0 < R) (h₁ : R ≤ 1) (he : B^2*R^2 ≤ c/4)
    (hf : Many d h c (U-v) k) : (k:ℝ)*(R^N*omega N*(c/4)^3) ≤ D := by
  obtain ⟨f,hsub,hsmall,hsep⟩ := hf
  have hh := s.upper.pos
  have hs : ∀ i, closedBall (f i) (R*h) ⊆ d.Ω := fun i =>
    (closedBall_subset_closedBall (mul_le_of_le_one_left hh.le h₁)).trans (hsub i)
  have hv (i) : c/2*h ≤ v (f i) := by
    have ht := s.upper.lower _ (subset_closure (hsub i (mem_closedBall_self hh.le)))
    have h := hsmall i
    rw [Pi.sub_apply] at h
    linarith only [h,ht]
  let S := fun i => ball (f i) (R*h)
  have hu : (⋃ i, S i) ⊆ d.Ω := iUnion_subset fun i => ball_subset_closedBall.trans (hs i)
  have hdis : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    exact le_trans (by nlinarith : R*h+R*h ≤ 2*h) (hsep i j hij)
  have hi : IntegrableOn (fun x => v x ^ 3) d.Ω :=
    (((classical_cont s.reg).pow 3).integrableOn_compact hd.compact).mono_set subset_closure
  have hp : 0 ≤ᵐ[volume.restrict d.Ω] (fun x => v x ^ 3) := by
    filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
    exact pow_nonneg (s.nonneg _ (subset_closure hx)) 3
  apply le_of_mul_le_mul_right _ (pow_pos hh (N+3))
  calc
    _ = ∑ _ : Fin k, R^N*omega N*(c/4)^3*h^(N+3) := by simp [mul_assoc]
    _ ≤ ∑ i, ∫ x in S i, v x^3 := Finset.sum_le_sum fun i _ =>
      s.local_mass hm hR he (hs i) (hv i)
    _ = ∫ x in ⋃ i, S i, v x^3 := (integral_iUnion_fintype (s := S)
      (fun _ => measurableSet_ball) hdis (fun i => hi.mono_set (ball_subset_closedBall.trans (hs i)))).symm
    _ ≤ cube d v := setIntegral_mono_set hi hp (Eventually.of_forall hu)
    _ ≤ _ := s.cost

lemma finite_capacity (hd : Geometry d) (hc : 0 < c) (D B : ℝ) :
    ∃ k : ℕ, ∀ {h C U v M θ}, Pair d h c C D U v →
      Member d B M θ h (U-v) → ¬ Many d h c (U-v) k := by
  obtain ⟨R,hR,h₁,he⟩ := choose_radius hc B
  obtain ⟨k,hk⟩ := exists_nat_gt (D / (R^N*omega N*(c/4)^3))
  have ho := omega_pos N
  refine ⟨k,?_⟩
  intro h C U v M θ s hm hf
  exact ((div_lt_iff₀ (by positivity)).mp hk).not_ge (s.budget hd hm hR h₁ he hf)

end Corner.Outside
