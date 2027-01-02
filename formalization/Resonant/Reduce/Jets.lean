module
public import Resonant.Reduce.Nullity
public import Resonant.Smooth.Combine

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}



lemma slices (hu : ContDiffAt ℝ ∞ (Function.uncurry U) (h,x)) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E N => iteratedFDeriv ℝ j (U z.1) z.2) (h,x) := by
  induction j with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ (E N) ℝ).symm.contDiff.contDiffAt).comp _ hu
  | succ j ih =>
    let D := fun z : ℝ × E N => iteratedFDeriv ℝ j (U z.1)
    have ht : ContDiffAt ℝ ∞ (Function.uncurry D) ((h,x),x) :=
      ih.comp (f := fun z : (ℝ × E N) × E N => (z.1.1,z.2)) ((h,x),x) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
    have hf := ht.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)
    simp_rw [iteratedFDeriv_succ_eq_comp_left]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E N) ℝ).symm.contDiff.contDiffAt).comp _ hf

lemma same_jet (hf : ClassicalField B.d f) (hg : ClassicalField B.d g)
    (hs : Same B.d f g) {j : ℕ} (hj : j ≤ 2) :
    EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g) B.d.closed := by
  have h : EqOn f g B.d.Ω := EqOn.mono subset_closure hs
  have he : EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g) B.d.Ω :=
    fun _ hx => ((h.eventuallyEq_of_mem (B.ok.isOpen.mem_nhds hx)).iteratedFDeriv ℝ j).eq_of_nhds
  have hj' : (j : ℕ∞ω) ≤ 2 := by exact_mod_cast hj
  exact he.of_subset_closure
    (fun y hy => ((hf.1 y hy).continuousAt_iteratedFDeriv hj').continuousWithinAt)
    (fun y hy => ((hg.1 y hy).continuousAt_iteratedFDeriv hj').continuousWithinAt)
    subset_closure Subset.rfl

lemma close_two (hb : 0 < b) (hf : ClassicalField B.d f)
    (hr : ∀ᶠ t in 𝓝 h, ClassicalField B.d (U t))
    (hs : Same B.d (U h) f)
    (hd : ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry U) (h,x)) :
    ∀ᶠ t in 𝓝 h, Close B.d 2 b (U t) f := by
  let K := ({h} : Set ℝ) ×ˢ B.d.closed
  let S := {z : ℝ × E N | ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (U z.1) z.2 -
    iteratedFDeriv ℝ j f z.2‖ < b}
  have hm : K ⊆ interior S := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    obtain rfl : t = h := ht
    rw [mem_interior_iff_mem_nhds]
    change ∀ᶠ z : ℝ × E N in 𝓝 (t,y), ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (U z.1) z.2 -
      iteratedFDeriv ℝ j f z.2‖ < b
    refine (eventually_all_finite (finite_Iic (2 : ℕ))).mpr fun j hj => ?_
    have hj' : (j : ℕ∞ω) ≤ 2 := by exact_mod_cast (show j ≤ 2 from hj)
    have hc := ((slices (hd _ hy) j).continuousAt.sub
      (((hf.1 _ hy).continuousAt_iteratedFDeriv hj').comp
        (continuousAt_snd (p := (t,y))))).norm
    exact hc.eventually (Iio_mem_nhds (by
      change ‖iteratedFDeriv ℝ j (U t) y - iteratedFDeriv ℝ j f y‖ < b
      rw [same_jet hr.self_of_nhds hf hs hj hy,sub_self,norm_zero]; exact hb))
  obtain ⟨V,W,ho,_,ht,hW,hsub⟩ := generalized_tube_lemma isCompact_singleton B.ok.compact
    isOpen_interior hm
  filter_upwards [ho.mem_nhds (ht (mem_singleton h)),hr] with t hv hu j hj y hy
  have hh : (j : ℕ∞ω) ≤ 2 := by exact_mod_cast hj
  rw [iteratedFDeriv_sub_apply ((hu.1 y hy).of_le hh) ((hf.1 y hy).of_le hh)]
  exact (show (t,y) ∈ S from interior_subset (hsub ⟨hv,hW hy⟩)) j hj

end Corner.Reduce

