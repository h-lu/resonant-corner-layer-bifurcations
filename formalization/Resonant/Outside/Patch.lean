module
public import Resonant.Outside.Correction

/-! A finite collection of boundary patches. The coefficient is
one on the part already covered and the normal derivative of the
correction is always this coefficient times the prescribed one. -/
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
variable {f g m : Field N} {η : ℝ} {a e : E N}

structure Patch (d : Data N) (u : Field N) (η : ℝ) (m g : Field N) : Prop where
  reg : ContDiff ℝ 2 m
  smooth : ContDiff ℝ 2 g
  bounds : ∀ x, m x ∈ Icc 0 1
  small : ∀ x, |g x| ≤ m x*(η*|d.q x|)
  vanishes : ∀ x ∈ d.surface, g =ᶠ[𝓝 x] 0
  zero : ∀ x ∈ frontier d.Ω, g x = 0
  deriv : ∀ x ∈ frontier d.Ω, ∀ e, Outward d.Ω x e →
    fderiv ℝ g x e = m x * fderiv ℝ u x e

lemma patch (hd : Geometry d) (ha : a ∈ frontier d.Ω) (hu : Smooth d.closed u)
    (he : 0 < η) : ∃ m g, Patch d u η m g ∧ m =ᶠ[𝓝 a] 1 := by
  obtain ⟨f,hf⟩ := local_correct hd ha hu he
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hf
  let b : ContDiffBump a := ⟨r/4,r/2,by linarith,by linarith⟩
  have hb : ContDiff ℝ 2 (b : Field N) := b.contDiff
  have ht : tsupport (b : Field N) ⊆ ball a r := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (show r/2 < r by linarith)
  have h0 (y) (hy : y ∉ tsupport (b : Field N)) : (b : Field N) * f =ᶠ[𝓝 y] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp [hz]
  refine ⟨b,(b : Field N) * f,⟨hb,?_,fun x => ⟨b.nonneg,b.le_one⟩,?_,?_,?_,?_⟩,
    b.eventuallyEq_one⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport (b : Field N)
    · exact hb.contDiffAt.mul (hs (ht hy)).1
    · exact (show ContDiffAt ℝ 2 (0 : Field N) y from contDiffAt_const).congr_of_eventuallyEq (h0 y hy)
  · intro y
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg b.nonneg]
    by_cases hy : b y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_left (hs (ht (subset_tsupport _ hy))).2.1.le b.nonneg
  · intro y hy
    apply h0
    intro h
    have hh := (hs (ht h)).2.1
    rw [hy.2,abs_zero,mul_zero] at hh
    exact hh.not_ge (abs_nonneg _)
  · intro y hy
    by_cases h : y ∈ tsupport (b : Field N)
    · simp [((hs (ht h)).2.2 hy).1]
    · exact (h0 y h).eq_of_nhds
  · intro y hy e he
    by_cases h : y ∈ tsupport (b : Field N)
    · obtain ⟨h₁,_,h₂⟩ := hs (ht h)
      obtain ⟨h₃,h₄⟩ := h₂ hy
      rw [fderiv_mul (hb.differentiable (by decide) y) (h₁.differentiableAt (by decide)),
        h₃,zero_smul,add_zero,smul_apply,smul_eq_mul,h₄ _ he]
    · simp [(h0 y h).fderiv_eq,(notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds]

lemma Patch.join {b G : Field N} (p : Patch d u η m g) (q : Patch d u η b G) :
    Patch d u η (m + (1-m)*b) (g + (1-m)*G) := by
  have hm : ContDiff ℝ 2 (1-m) := contDiff_const.sub p.reg
  refine ⟨p.reg.add (hm.mul q.reg),p.smooth.add (hm.mul q.smooth),?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨h₁,h₂⟩ := p.bounds x
    obtain ⟨h₃,h₄⟩ := q.bounds x
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,mem_Icc]
    constructor
    · exact add_nonneg h₁ (mul_nonneg (sub_nonneg.mpr h₂) h₃)
    · nlinarith
  · intro x
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
    have h := sub_nonneg.mpr (p.bounds x).2
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg h,add_mul,mul_assoc (1-m x)]
    exact add_le_add (p.small x) (mul_le_mul_of_nonneg_left (q.small x) h)
  · intro x hx
    filter_upwards [p.vanishes x hx,q.vanishes x hx] with y hy hz
    simp [hy,hz]
  · intro x hx
    simp [p.zero x hx,q.zero x hx]
  · intro x hx e he
    have hm' : DifferentiableAt ℝ (1-m) x := hm.differentiable (by decide) x
    have hG := q.smooth.differentiable (by decide) x
    rw [fderiv_add (p.smooth.differentiable (by decide) x) (hm'.mul hG),
      fderiv_mul hm' hG,q.zero x hx,zero_smul,add_zero,add_apply,smul_apply,smul_eq_mul,
      p.deriv _ hx _ he,q.deriv _ hx _ he,Pi.add_apply,Pi.mul_apply]
    ring

lemma corrected (hd : Geometry d) (hu : Smooth d.closed u) (he : 0 < η) :
    ∃ v, ClassicalField d v ∧ (∀ x, |v x - u x| ≤ η*|d.q x|) ∧
      ∀ x ∈ d.surface, v =ᶠ[𝓝 x] u := by
  classical
  choose! b g hp hb using fun x hx => patch hd hx hu he (a := x)
  have hc : IsCompact (frontier d.Ω) :=
    hd.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let U := fun x => {y | b x y = 1}
  obtain ⟨s,hs,hcov⟩ := hc.elim_nhds_subcover U hb
  have all (t : Finset (E N)) (ht : ∀ x ∈ t, x ∈ frontier d.Ω) :
      ∃ m G, Patch d u η m G ∧ ∀ x ∈ t, ∀ y ∈ U x, m y = 1 := by
    induction t using Finset.induction with
    | empty =>
      refine ⟨0,0,⟨contDiff_const,contDiff_const,?_,?_,?_,?_,?_⟩,by simp⟩ <;> simp
    | @insert a t ha ih =>
      have ha' := ht a (Finset.mem_insert_self ..)
      obtain ⟨m,G,hp',h⟩ := ih fun _ hx => ht _ (Finset.mem_insert_of_mem hx)
      refine ⟨_,_,(hp a ha').join hp',?_⟩
      intro x hx y hy
      simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [show b _ y = 1 from hy]; ring
      · rw [h x hx y hy]; ring
  obtain ⟨m,G,hG,h⟩ := all s hs
  refine ⟨u-G,⟨fun x hx => ((hu x hx).of_le (by simp)).sub hG.smooth.contDiffAt,?_⟩,?_,?_⟩
  · intro x hx e he
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
    rw [fderiv_sub ((hu x (frontier_subset_closure hx)).differentiableAt (by simp))
      (hG.smooth.differentiable (by decide) x),sub_apply,hG.deriv x hx _ he,
      h y hy x hxy,one_mul,sub_self]
  · intro x
    rw [Pi.sub_apply,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact (hG.small x).trans (mul_le_of_le_one_left (by positivity) (hG.bounds x).2)
  · intro x hx
    filter_upwards [hG.vanishes x hx] with y hy
    simp [hy]

end Corner.Outside
