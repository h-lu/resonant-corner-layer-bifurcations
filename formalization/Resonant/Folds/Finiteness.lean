module
public import Resonant.Folds.Dense

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}


lemma reg.isolated (hp : reg z p) : ∀ᶠ q in 𝓝 p, root z q → q = p := by
  obtain ⟨A,hA⟩ := hp.inv
  have h : HasStrictFDerivAt (aug z) (A : Y B →L[ℝ] Y B) p := by
    rw [hA]
    exact (smooth_aug z).hasStrictFDerivAt (by simp)
  filter_upwards [h.eventually_left_inverse] with q hq hq'
  rw [← hq,hq'.2,← hp.1.2,h.localInverse_apply_image]

lemma finite_box {R : ℝ} (hR : 0 < R) (hg : good R z) : (box R z).Finite := by
  apply (compact_box hR z).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro p hp
  have h : reg z p := ⟨hp.1,hg p hp⟩
  obtain ⟨O,hO,ho,hp'⟩ := _root_.mem_nhds_iff.mp h.isolated
  exact ⟨O,ho,eq_singleton_iff_unique_mem.mpr
    ⟨⟨hp',hp⟩,fun _ hx => hO hx.1 hx.2.1⟩⟩

lemma singular_root (hg : Smooth B.d.closed g) (hs : Singular (B.d.perturb g) h f) :
    ∃ u v : X B, root (restricted B hg) (h^3,u,v) ∧ ∀ x : B.d.closed, f x = u x := by
  let u := res B (classical_cont (sol_classical hs.1))
  have he : ∀ x : B.d.closed, f x = u x := fun _ => rfl
  obtain ⟨φ,hφ⟩ := hs.2
  obtain ⟨v,hn,hv,_⟩ := kernel_of_zero hs.1.1 he hφ
  exact ⟨u,v,(root_iff ..).mpr ⟨pow_pos hs.1.1 _,hn,to_eqn hg hs.1 he,hv⟩,he⟩

lemma singular_finite (hg : Smooth B.d.closed g) {R C : ℝ} (hR : 0 < R)
    (hj : good R (restricted B hg))
    (hl : R⁻¹ ≤ a^3) (hu : b^3 ≤ R) (hc : 0 < C) (hC : C ≤ R) :
    {h ∈ Icc a b | ∃ f, Singular (B.d.perturb g) h f ∧ SupLE (B.d.perturb g) f C}.Finite := by
  have hm := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow (R := ℝ)
  apply Set.Finite.of_finite_image (f := fun x : ℝ => x^3) _ hm.injective.injOn
  apply ((finite_box hR hj).image Prod.fst).subset
  rintro _ ⟨h,⟨hh,f,hs,hb⟩,rfl⟩
  obtain ⟨u,v,hp,he⟩ := singular_root hg hs
  refine ⟨(h^3,u,v),⟨hp,⟨hl.trans (hm.monotone hh.1),(hm.monotone hh.2).trans hu⟩,?_⟩,rfl⟩
  refine le_trans ((u.norm_le hc.le).mpr ?_) hC
  intro x
  rw [← he,Real.norm_eq_abs]
  exact hb x x.2


end Corner.Folds

