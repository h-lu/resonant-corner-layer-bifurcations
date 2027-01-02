module
public import Proofs.Spectrum.Compact
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

/-! A complete family of weak eigenfunctions and the recovery of the
classical eigenvalue equation on the whole line. -/
@[expose] public noncomputable section
namespace Tangential.LineForm
open MeasureTheory Filter Set
open scoped ContDiff Topology RealInnerProductSpace
variable {A : Weight}

def Eigen (u : graph A) (κ : ℝ) := ∀ v : graph A, ⟪u,v⟫ = κ * ⟪J A u,J A v⟫

lemma basis (hA : ∀ t, |t| ≤ A t^2) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (κ : s → ℝ) (u : s → graph A),
      (∀ i, J A (u i) = b i) ∧ (∀ i, Eigen (u i) (κ i)) ∧
      (∀ C, {i | κ i ≤ C}.Finite) := by
  let B : graph A →L[ℝ] graph A →L[ℝ] ℝ := innerSL ℝ (E := graph A)
  have hb : IsCoercive B := by
    refine ⟨1,one_pos,fun u => ?_⟩
    change 1*‖u‖*‖u‖ ≤ ⟪u,u⟫
    rw [one_mul,real_inner_self_eq_norm_sq,sq]
  have hsy : ∀ u v : graph A, B u v = B v u := fun u v => real_inner_comm v u
  have hc := compact hA
  obtain ⟨s,b,κ,u,hb',hp,_,hj,he,_⟩ :=
    hb.exists_hilbertBasis_forall_apply_eq_smul_inner hc (dense A) hsy
  have hu : ∀ i, J A (u i) = b i := by rw [hb']; exact hj
  exact ⟨s,b,κ,u,hu,he,hb.finite_setOf_le_of_orthonormal hc b.orthonormal hp hu he⟩

def rhs (u : graph A) (κ t : ℝ) := (1 + A t ^ 2 - κ) * rep u t

lemma cont_rhs (u : graph A) (κ : ℝ) : Continuous (rhs u κ) :=
  ((continuous_const.add (A.continuous.pow 2)).sub continuous_const).mul (rep_cont u)

lemma Eigen.second {u : graph A} {κ : ℝ} (h : Eigen u κ) :
    Weak (D A u) (rhs u κ) := by
  refine (weak_iff (loc _) (cont_rhs u κ).locallyIntegrable).mpr fun φ => ?_
  have he : ⟪embed A φ,u⟫ = κ * ⟪J A (embed A φ),J A u⟫ := by
    rw [real_inner_comm u,real_inner_comm (J A u)]
    exact h _
  rw [graph_inner,J_embed,D_embed,M_embed] at he
  have hm : ⇑(M A u) =ᵐ[volume] fun t => A t * rep u t :=
    (weight_ae u).trans (EventuallyEq.rfl.mul (rep_ae u))
  rw [inner_ae (test_ae _) (rep_ae _),inner_ae (testD_ae _) EventuallyEq.rfl,
    inner_ae (testW_ae _ _) hm] at he
  let p : Line := fun t => φ.1 t * rep u t
  let q : Line := fun t => A t * φ.1 t * (A t * rep u t)
  have hp : Integrable p :=
    (φ.2.1.continuous.mul (rep_cont u)).integrable_of_hasCompactSupport φ.2.2.mul_right
  have hq : Integrable q := ((A.continuous.mul φ.2.1.continuous).mul
    (A.continuous.mul (rep_cont u))).integrable_of_hasCompactSupport φ.2.2.mul_left.mul_right
  have eq : (fun t => φ.1 t * rhs u κ t) = fun t => p t + q t - κ * p t := by
    funext t; unfold p q rhs; ring
  rw [eq,integral_sub (g := fun t => κ*p t) (μ := volume) (show Integrable (fun t => p t + q t) from hp.add hq) (hp.const_mul κ),integral_add hp hq,integral_const_mul]
  unfold p q
  linarith

lemma classical_of_weak {f g : Line} (h : Weak f g) (hc : Continuous g) :
    ∃ v : Line, f =ᵐ[volume] v ∧ ∀ t, HasDerivAt v (g t) t := by
  obtain ⟨c,hc'⟩ := h.exists_ae_eq_add_intervalIntegral_top 0
  refine ⟨_,hc',fun t => ?_⟩
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

lemma Eigen.classical {u : graph A} {κ : ℝ} (h : Eigen u κ) :
    ContDiff ℝ 2 (rep u) ∧ (∀ t, deriv (deriv (rep u)) t = rhs u κ t) ∧
    ⇑(D A u) =ᵐ[volume] deriv (rep u) := by
  obtain ⟨v,he,hv⟩ := classical_of_weak h.second (cont_rhs u κ)
  have hd : Differentiable ℝ v := fun t => (hv t).differentiableAt
  have hr (t : ℝ) : HasDerivAt (rep u) (v t) t := by
    have he' : rep u = fun y => (exists_primitive u).choose + ∫ s in (0:ℝ)..y, v s := by
      funext y
      unfold rep
      rw [intervalIntegral.integral_congr_ae (g := v) (he.mono fun _ h _ => h)]
    rw [he']
    exact (intervalIntegral.integral_hasDerivAt_right (hd.continuous.intervalIntegrable _ _)
      (hd.continuous.stronglyMeasurableAtFilter _ _) hd.continuous.continuousAt).const_add _
  have hh : deriv (rep u) = v := funext fun t => (hr t).deriv
  have hh' : deriv v = rhs u κ := funext fun t => (hv t).deriv
  rw [hh,hh']
  refine ⟨?_,fun _ => rfl,he⟩
  change ContDiff ℝ ((0+1)+1) (rep u)
  rw [contDiff_succ_iff_deriv,hh,contDiff_succ_iff_deriv,hh',contDiff_zero]
  exact ⟨fun t => (hr t).differentiableAt,by simp,hd,by simp,cont_rhs _ _⟩

theorem Eigen.mode {u : graph A} {κ : ℝ} (h : Eigen u κ) (hn : ‖J A u‖ = 1)
    {V : Line} {d : ℝ} (he : ∀ t, 1+A t^2 = 2 * V t + d) :
    LineMode V (κ-d) (rep u) ∧ (∫ t, rep u t ^ 2) = 1 := by
  have h1 : (∫ t, rep u t ^ 2) = 1 := by
    rw [← show ‖J A u‖^2 = ∫ t, rep u t ^ 2 from
      (norm_sq _).trans (integral_congr_ae ((rep_ae u).mono fun _ he => congrArg (fun z => z^2) he))]
    rw [hn]; norm_num
  obtain ⟨hc,hdd,_⟩ := h.classical
  refine ⟨⟨hc,(Lp.memLp _).ae_eq (rep_ae _),h1.symm ▸ one_pos,fun t => ?_⟩,h1⟩
  rw [hdd,rhs,he]; ring

end Tangential.LineForm

