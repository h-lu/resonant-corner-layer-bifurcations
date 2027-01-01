module
public import Proofs.Spectrum.Form
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-! Test functions, density, and the continuous representative. -/
@[expose] public noncomputable section
namespace Tangential.LineForm
open MeasureTheory Set Filter TauCeti
open scoped ContDiff Topology RealInnerProductSpace
variable {A : Weight}

abbrev Weak (f g : Line) := HasWeakLineDerivOn volume ⊤ f g 1

lemma weak_iff {f g : Line} (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    Weak f g ↔ ∀ φ : Test, (∫ t, deriv φ.1 t * f t) = -(∫ t, φ.1 t * g t) := by
  rw [Weak,hasWeakLineDerivOn_iff (hf.locallyIntegrableOn _) (hg.locallyIntegrableOn _)]
  constructor
  · intro h φ
    simpa only [TauCeti.lineDeriv_one,smul_eq_mul] using h φ.1 φ.2.1 φ.2.2 (subset_univ _)
  · intro h φ hr hs _
    simpa only [TauCeti.lineDeriv_one,smul_eq_mul] using h ⟨φ,hr,hs⟩

lemma weak (u : graph A) : Weak (J A u) (D A u) := by
  apply (weak_iff (loc _) (loc _)).mpr
  intro φ
  have he : ⟪testD φ,J A u⟫ = -⟪test φ,D A u⟫ := ((mem_graph A _).mp u.property φ).1
  rwa [inner_ae (testD_ae _) EventuallyEq.rfl,inner_ae (test_ae _) EventuallyEq.rfl] at he

lemma weak_smooth (φ : Test) : Weak φ.1 (deriv φ.1) := by
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    (φ.2.1.continuous.locallyIntegrable.locallyIntegrableOn _)
    ((φ.2.1.continuous_deriv (by simp)).locallyIntegrable.locallyIntegrableOn _) ?_
  intro t _
  have hh := (φ.2.1.differentiable (by simp) t).lineDifferentiableAt (v := (1:ℝ))
  simpa only [TauCeti.lineDeriv_one] using hh.hasLineDerivAt

def embed (A : Weight) (φ : Test) : graph A := by
  refine ⟨WithLp.toLp 2 (test φ,WithLp.toLp 2 (testD φ,testW A φ)),(mem_graph A _).mpr ?_⟩
  intro ψ
  change ⟪testD ψ, test φ⟫ = -⟪test ψ, testD φ⟫ ∧ ⟪testW A ψ,test φ⟫ = ⟪test ψ,testW A φ⟫
  rw [inner_ae (testD_ae _) (test_ae _),inner_ae (test_ae _) (testD_ae _),
    inner_ae (testW_ae _ _) (test_ae _),inner_ae (test_ae _) (testW_ae _ _)]
  refine ⟨(weak_iff φ.2.1.continuous.locallyIntegrable
    (φ.2.1.continuous_deriv (by simp)).locallyIntegrable).mp (weak_smooth φ) ψ,?_⟩
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

@[simp] lemma J_embed (A : Weight) (φ : Test) : J A (embed A φ) = test φ := rfl
@[simp] lemma D_embed (A : Weight) (φ : Test) : D A (embed A φ) = testD φ := rfl
@[simp] lemma M_embed (A : Weight) (φ : Test) : M A (embed A φ) = testW A φ := rfl

lemma dense (A : Weight) : DenseRange (J A) := by
  let R := LinearMap.range (J A).toLinearMap
  have he : Rᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    change g = 0
    apply Lp.ext
    refine EventuallyEq.trans (ae_eq_zero_of_integral_contDiff_smul_eq_zero (loc _) ?_)
      (Lp.coeFn_zero ℝ 2 volume).symm
    intro f hf hc
    let φ : Test := ⟨f,hf,hc⟩
    have hh := (R.mem_orthogonal g).mp hg (test φ) ⟨embed A φ,rfl⟩
    rw [inner_ae (test_ae _) EventuallyEq.rfl] at hh
    exact hh
  have ht : R.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,he,Submodule.bot_orthogonal_eq_top]
  change Dense (R : Set H)
  rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,ht,Submodule.top_coe]

lemma exists_primitive (u : graph A) :
    ∃ c : ℝ, ⇑(J A u) =ᵐ[volume] fun t => c + ∫ s in (0:ℝ)..t, D A u s :=
  (weak u).exists_ae_eq_add_intervalIntegral_top 0

def rep (u : graph A) (t : ℝ) := (exists_primitive u).choose + ∫ s in (0:ℝ)..t, D A u s
lemma rep_ae (u : graph A) : ⇑(J A u) =ᵐ[volume] rep u := (exists_primitive u).choose_spec

lemma interval (f : H) (x y : ℝ) : IntervalIntegrable f volume x y :=
  intervalIntegrable_iff.mpr (((loc f).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
lemma rep_sub (u : graph A) (x y : ℝ) : rep u y - rep u x = ∫ t in x..y, D A u t := by
  unfold rep
  rw [add_sub_add_left_eq_sub]
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (interval _ 0 x) (interval _ x y)).symm

lemma rep_cont (u : graph A) : Continuous (rep u) :=
  continuous_const.add (intervalIntegral.continuous_primitive (interval (D A u)) 0)

end Tangential.LineForm

