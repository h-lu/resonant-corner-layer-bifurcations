module
public import Resonant.Folds.PDE

/-! The spectral equation in the continuous realization. The
physical operator in Mode divides the unscaled linearization by h. -/
public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}

lemma pair_rep (hu : ∀ x : B.d.closed, f x = u x) (hv : ∀ x : B.d.closed, g x = v x) :
    pair B u v = Pairing B.d f g := by
  rw [pair_field]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem B.ok.isOpen.measurableSet] with x hx
  rw [extn_eq u (subset_closure hx),extn_eq v (subset_closure hx),← hu,← hv]

lemma pair_cube (hu : ∀ x : B.d.closed, f x = u x) :
    pair B u (u*u) = cube B.d f := by
  rw [pair_rep hu (g := fun x => f x*f x) (fun x => by simp [hu]),Pairing,cube]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

lemma eigen_iff (u v : X B) (a μ : ℝ) : L a u v = μ • S B v ↔
    a • v = S B (V a u*v + μ • v) := by
  rw [L_apply,sub_eq_iff_eq_add',map_add,map_smul]

lemma eigen_field (ha : 0 < a) (hf : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 f x)
    (hu : ∀ x : B.d.closed, f x = u x)
    (he : L a u v = μ • S B v) :
    ∃ φ, ClassicalField B.d φ ∧ (∀ x : B.d.closed, φ x = v x) ∧
      ∀ x : B.d.closed, -a*Lap φ x + 2*(f x-B.d.p x)*φ x = μ*φ x := by
  rw [eigen_iff] at he
  obtain ⟨w,hw,hw'⟩ := first_rep ha he
  let F := fun x => (a - 2*(f x-B.d.p x))*w x + μ*w x
  have hF : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 F x := by
    intro x hx
    have hm := (B.ok.mean_smooth _ hx).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    exact ((contDiffAt_const.sub (contDiffAt_const.mul ((hf _ hx).sub hm))).mul
      hw.contDiffAt).add (contDiffAt_const.mul hw.contDiffAt)
  obtain ⟨φ,hφ,hφ',hp⟩ := second_rep ha he hF
    (fun x => by simp [F,V_apply,hu,hw'])
  refine ⟨φ,hφ,hφ',fun x => ?_⟩
  have h := hp x
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    smul_eq_mul,V_apply,← hu,← hφ'] at h
  linarith only [h]

lemma mode_of_eigen (hh : 0 < h) (hf : ClassicalField B.d f)
    (hu : ∀ x : B.d.closed, f x = u x) (he : L (h^3) u v = μ • S B v)
    (hn : pair B v v = 1) (g : Field N) :
    ∃ φ, Mode (B.d.perturb g) h f (μ/h) φ ∧ ∀ x : B.d.closed, φ x = v x := by
  obtain ⟨φ,hφ,hφ',hp⟩ := eigen_field (pow_pos hh _) (fun _ hx =>
    (hf.1 _ hx).of_le (by decide)) hu he
  refine ⟨φ,⟨hφ,(pair_rep hφ' hφ').symm.trans hn,?_⟩,hφ'⟩
  intro x hx
  change (-(h^3)*Lap φ x + 2*(f x-B.d.p x)*φ x)/h = μ/h*φ x
  rw [show -(h^3)*Lap φ x + 2*(f x-B.d.p x)*φ x = μ*φ x from hp ⟨x,subset_closure hx⟩]
  ring

lemma eigen_of_mode (hh : 0 < h) (hu : ∀ x : B.d.closed, f x = u x)
    (hm : Mode (B.d.perturb g) h f μ φ) (hv : ∀ x : B.d.closed, φ x = v x) :
    pair B v v = 1 ∧ L (h^3) u v = (μ*h) • S B v := by
  refine ⟨(pair_rep hv hv).trans hm.2.1,(eigen_iff ..).mpr ?_⟩
  apply classical_eq_open (pow_pos hh _) hm.1 hv
  intro x hx
  have h := hm.2.2 _ hx
  rw [P,div_eq_iff hh.ne'] at h
  unfold Lin at h
  change _ + 2*(f x-B.d.p x)*φ x = _ at h
  rw [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
    V_apply,smul_eq_mul,← hu,← hv]
  linarith only [h]

lemma zero_of_kernel (hh : 0 < h) (hf : ClassicalField B.d f)
    (hu : ∀ x : B.d.closed, f x = u x) (he : L (h^3) u v = 0)
    (hn : pair B v v = 1) (g : Field N) :
    ∃ φ, Mode (B.d.perturb g) h f 0 φ ∧ ∀ x : B.d.closed, φ x = v x := by
  simpa using mode_of_eigen hh hf hu (μ := 0) (v := v) (by simpa using he) hn g

lemma kernel_of_zero (hh : 0 < h) (hu : ∀ x : B.d.closed, f x = u x)
    (hm : Mode (B.d.perturb g) h f 0 φ) :
    ∃ v : X B, pair B v v = 1 ∧ L (h^3) u v = 0 ∧ ∀ x : B.d.closed, φ x = v x := by
  let v := res B (f := φ) (classical_cont (d := B.d) hm.1)
  have hv : ∀ x : B.d.closed, φ x = v x := fun _ => rfl
  obtain ⟨hn,he⟩ := eigen_of_mode hh hu hm hv
  exact ⟨v,hn,by simpa using he,hv⟩

end Corner.Folds
