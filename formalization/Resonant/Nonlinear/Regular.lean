module
public import Resonant.Nonlinear.Weak

/-! Bounded semilinear Neumann problems. The quotient by an offset
solution is initially only measurable. The first regularity step
makes the quotient C¹ up to the boundary. -/
@[expose] public noncomputable section
namespace Corner.Nonlinear
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {N : ℕ} {d : Data N} {hd : Geometry d} {u : Space hd}
  {Ω : Set (E N)} {a v e : E N} {r : ℝ} {V : Field N}
variable {f : E N × ℝ → ℝ} {R : ℝ}

def Source (d : Data N) (f : E N × ℝ → ℝ) :=
  ∀ x ∈ d.closed, ∀ b : ℝ, ContDiffAt ℝ 1 f (x,b)

lemma coefficient (hf : Source d f) (hb : ∀ᵐ x ∂volume.restrict d.Ω, J hd u x ∈ Icc 1 R) :
    ∃ V : Field N, Measurable V ∧ (∃ C, ∀ x, ‖V x‖ ≤ C) ∧
      ∀ᵐ x ∂volume.restrict d.Ω, V x * J hd u x = f (x,J hd u x) := by
  classical
  let S := d.closed ×ˢ Icc 1 R
  let g := fun p : E N × ℝ => f p / p.2
  have hs : IsCompact S := hd.compact.prod isCompact_Icc
  have hg : ContinuousOn g S := by
    intro p hp
    exact (((hf p.1 hp.1 p.2).continuousAt.div continuousAt_snd
      (zero_lt_one.trans_le hp.2.1).ne')).continuousWithinAt
  let V := S.piecewise g 0 ∘ (fun x => (x,J hd u x))
  have hm := hg.measurable_piecewise (g := 0) continuousOn_const hs.measurableSet
  refine ⟨V,hm.comp (measurable_id.prodMk (Lp.stronglyMeasurable _).measurable),?_,?_⟩
  · obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hg
    refine ⟨max C 0,fun x => ?_⟩
    by_cases hx : (x,J hd u x) ∈ S
    · simp only [V,Function.comp_apply,piecewise_eq_of_mem _ _ _ hx]
      exact (hC _ hx).trans (le_max_left ..)
    · simp [V,hx]
  · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet,hb] with x hx hu
    have hs : (x,J hd u x) ∈ S := ⟨subset_closure hx,hu⟩
    simp only [V,Function.comp_apply,piecewise_eq_of_mem _ _ _ hs,g]
    exact div_mul_cancel₀ _ (zero_lt_one.trans_le hu.1).ne'

lemma positive (hf : Source d f) (hb : ∀ᵐ x ∂volume.restrict d.Ω, J hd u x ∈ Icc 1 R)
    (hu : WeakLap u (fun x => f (x,J hd u x))) :
    ∃ g : Field N, ClassicalField d g ∧ Represents u (fieldJet g) ∧
      ∀ x ∈ d.Ω, Lap g x = f (x,g x) := by
  obtain ⟨V,hV,hC,he⟩ := coefficient hf hb
  have hc : Elliptic.Bounds hd.openSet (fun _ => 1) V :=
    ⟨⟨1,1,uniformlyEllipticOn_const_one_one _⟩,aestronglyMeasurable_const,
      hV.aestronglyMeasurable,⟨_,fun x _ => hC.choose_spec x⟩,⟨0,(LipschitzWith.const _).lipschitzOnWith⟩⟩
  obtain ⟨g,hg,hg'⟩ := global_first hd u hV hC (hu.linear hc he)
  have hp : ∀ x ∈ d.closed, 1 ≤ g x :=
    le_closed (f := fun _ => 1) hd continuousOn_const hg.continuous.continuousOn
      ((hb.and hg').mono fun _ h => h.1.1.trans_eq h.2)
  let U := fun x => f (x,g x) / g x
  have hU (x) (hx : x ∈ d.closed) : ContDiffAt ℝ 1 U x :=
    ((hf x hx (g x)).comp x (contDiffAt_id.prodMk hg.contDiffAt)).div
      hg.contDiffAt (zero_lt_one.trans_le (hp x hx)).ne'
  have hct : ContinuousOn U d.closed := fun x hx => (hU x hx).continuousAt.continuousWithinAt
  obtain ⟨C,H⟩ := hd.compact.exists_bound_of_continuousOn hct
  have hbd : ∃ C, ∀ x ∈ d.Ω, ‖U x‖ ≤ C := ⟨C,fun x hx => H x (subset_closure hx)⟩
  have hlin : ∀ᵐ x ∂volume.restrict d.Ω, U x * J hd u x = f (x,J hd u x) := by
    filter_upwards [hg',ae_restrict_mem hd.isOpen.measurableSet] with x hx hy
    rw [hx]
    exact div_mul_cancel₀ _ (zero_lt_one.trans_le (hp x (subset_closure hy))).ne'
  obtain ⟨g',h',hr,he'⟩ := classical_neumann hd u hU hbd
    (hu.linear (laplace_bounds (hct.mono subset_closure) hbd) hlin)
  have heq := eq_closed hd hg.continuous.continuousOn (classical_cont h') (hg'.symm.trans (val hr))
  refine ⟨g',h',hr,fun x hx => ?_⟩
  rw [he' x hx,← heq (subset_closure hx)]
  exact div_mul_cancel₀ _ (zero_lt_one.trans_le (hp _ (subset_closure hx))).ne'

lemma regular (hf : Source d f) (hb : ∀ᵐ x ∂volume.restrict d.Ω, ‖J hd u x‖ ≤ R)
    (hu : WeakLap u (fun x => f (x,J hd u x))) :
    ∃ g : Field N, ClassicalField d g ∧ Represents u (fieldJet g) ∧
      ∀ x ∈ d.Ω, Lap g x = f (x,g x) := by
  let c := R+1
  obtain ⟨z,hz,hz'⟩ := const_rep hd c
  have he : ⇑(J hd (u+z)) =ᵐ[volume.restrict d.Ω] fun x => J hd u x + c := by
    rw [map_add]
    exact (Lp.coeFn_add ..).trans (EventuallyEq.rfl.add (val hz))
  let F := fun p : E N × ℝ => f (p.1,p.2-c)
  have hs : Source d F := fun x hx b =>
    (hf x hx (b-c)).comp (x,b) (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
  have hh : ∀ᵐ x ∂volume.restrict d.Ω, J hd (u+z) x ∈ Icc 1 (R+c) := by
    filter_upwards [hb,he] with x hx hx'
    rw [Real.norm_eq_abs,abs_le] at hx
    rw [hx',mem_Icc]; unfold c; constructor <;> linarith
  have hweak : WeakLap (u+z) (fun x => F (x,J hd (u+z) x)) := by
    intro w
    refine Eq.trans (congrArg (⟪G hd (u+z),G hd w⟫ + ·) (integral_congr_ae ?_))
      (hu.offset hz' w)
    filter_upwards [he] with x hx
    simp only [F,hx,add_sub_cancel_right]
  obtain ⟨g,hg,hg',hP⟩ := positive hs hh hweak
  have hc := const_classical d c
  refine ⟨g - (fun _ => c),sub_classical hg hc,?_,?_⟩
  · simpa using sub_rep hg hc hg' hz
  · intro x hx
    rw [Lap,(hg.1 _ (subset_closure hx)).laplacian_sub (hc.1 x (subset_closure hx)),
      InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero]
    exact hP x hx

end Corner.Nonlinear
