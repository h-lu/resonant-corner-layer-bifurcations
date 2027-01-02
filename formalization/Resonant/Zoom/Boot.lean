module
public import Resonant.Zoom.Algebra

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}



lemma D_comm (hf : ContDiffAt ℝ 2 f x) (v w : E N) :
    D (D f v) w x = D (D f w) v x :=
  (D_deriv hf v w).trans ((Hess_symm hf w v).trans (D_deriv hf w v).symm)

lemma lap_D (hf : ContDiffAt ℝ ∞ f x) (v : E N) :
    Lap (D f v) x = D (Lap f) v x := by
  have h2 : ContDiffAt ℝ 2 f x := hf.of_le (by simp)
  have he : Lap f =ᶠ[𝓝 x] fun y => ∑ i, D (D f (standard i)) (standard i) y :=
    (h2.eventually (by decide)).mono fun y hy => lap_d hy
  have hk (i : Fin N) : DifferentiableAt ℝ (D (D f (standard i)) (standard i)) x :=
    (D_inf (D_inf hf _) _).differentiableAt (by simp)
  change Lap (D f v) x = fderiv ℝ (Lap f) x v
  rw [lap_d ((D_inf hf v).of_le (by simp)),he.fderiv_eq,fderiv_fun_sum
    (fun i _ => hk i),sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : D (D f v) (standard i) =ᶠ[𝓝 x] D (D f (standard i)) v :=
    (h2.eventually (by decide)).mono fun y hy => D_comm hy _ _
  unfold D at hm ⊢
  rw [hm.fderiv_eq]
  exact D_comm ((D_inf hf (standard i)).of_le (by simp)) v (standard i)

def delta (A : ι → Field N) := fun i => Lap (A i)

lemma Local.gradient (ha : Local l A) (h : Bdd l A) (k : Bdd l (delta A)) (R : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → ‖fderiv ℝ (A i) x‖ ≤ C := by
  obtain ⟨C,hc,hC⟩ := h (R+1)
  obtain ⟨D,hd,hD⟩ := k (R+1)
  refine ⟨lip N (C+D),by unfold lip; positivity,?_⟩
  filter_upwards [ha (R+1),hC,hD] with i hi hu hv x hx
  apply Zoom.gradient (by positivity)
  intro y hy
  have hy' : ‖y‖ ≤ R+1 := by
    rw [mem_closedBall,dist_eq_norm] at hy
    linarith [norm_sub_norm_le y x]
  exact ⟨(hi _ hy').of_le (by simp),(hu _ hy').trans (by linarith),
    (hv _ hy').trans (by linarith)⟩

lemma Local.directional (ha : Local l A) (h : Bdd l A) (k : Bdd l (delta A)) (v : E N) :
    Bdd l (Zoom.diff A v) := by
  intro R
  obtain ⟨C,hC,hb⟩ := ha.gradient h k R
  refine ⟨C*‖v‖+1,by positivity,?_⟩
  filter_upwards [hb] with i hi x hx
  rw [Zoom.diff,D,← Real.norm_eq_abs]
  exact ((fderiv ℝ (A i) x).le_of_opNorm_le (hi _ hx) v).trans (by linarith)

lemma Local.gain (ha : Local l A) (h : Bdd l A) (k : FiniteBounds l (delta A) n) :
    FiniteBounds l A (n+1) := by
  induction n generalizing A with
  | zero => exact ⟨h,ha.directional h k⟩
  | succ n ih =>
    refine ⟨h,fun v => ih (ha.diff v) (ha.directional h k.base v) ((k.2 v).congr ?_)⟩
    exact fun R => (ha R).mono fun i hi x hx => (lap_D (hi _ hx) v).symm

lemma boot (ha : Local l A) (h : Bdd l A)
    (hb : ∀ n, FiniteBounds l A n → FiniteBounds l (delta A) n) :
    BoundedJets l A := by
  refine ⟨ha,fun n => ?_⟩
  induction n with
  | zero => exact h
  | succ n ih => exact ha.gain h (hb n ih)

lemma BoundedJets.delta (h : BoundedJets l A) : BoundedJets l (delta A) := by
  have hk (s : Finset (Fin N)) : BoundedJets l
      (fun i x => ∑ j ∈ s, D (D (A i) (standard j)) (standard j) x) := by
    induction s using Finset.induction with
    | empty => simpa using (BoundedJets.fixed (N := N) (l := l) 0)
    | @insert j s hj ih =>
      refine (((h.diff (standard j)).diff (standard j)).add ih).congr ?_
      exact fun _ => Eventually.of_forall fun i x _ => by rw [Finset.sum_insert hj]; rfl
  exact (hk Finset.univ).congr fun R => (h.1 R).mono fun i hi x hx =>
    (lap_d ((hi x hx).of_le (by simp))).symm

end Corner.Zoom

