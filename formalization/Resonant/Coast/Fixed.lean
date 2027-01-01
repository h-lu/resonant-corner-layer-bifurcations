module
public import Resonant.Mobile.Motion
public import Resonant.Reference.Wall
public import Resonant.Locality.Tube

@[expose] public noncomputable section
namespace Corner.Coast
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}

/-- A smooth defining function on the whole closure, nonzero throughout the interior. -/
structure Defining (d : Data N) (q : Field N) : Prop where
  smooth : Smooth d.closed q
  negative : ∀ x ∈ d.Ω, q x < 0
  edge : ∀ x ∈ frontier d.Ω, Defines d q x

lemma collar_cut (d : Data N) (hr : 0 < r) :
    ∃ f : Field N, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ frontier d.Ω, f =ᶠ[𝓝 x] 1) ∧ ∀ x ∈ tsupport f, bdryDist d x < r := by
  have hc : Continuous (bdryDist d) := continuous_infDist_pt _
  obtain ⟨f,hf,he,hs,ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_lt hc (continuous_const (y := r/2)))
    (isClosed_le hc (continuous_const (y := r/4))) (fun _ hx => by
      change _ ≤ r/4 at hx
      exact lt_of_le_of_lt hx (by linarith))
  refine ⟨f,hf,fun x => he (mem_range_self x),?_,?_⟩
  · intro x hx
    have hb : bdryDist d x = 0 := infDist_zero_of_mem hx
    filter_upwards [hc.continuousAt.eventually (Iic_mem_nhds
      (by rw [hb]; positivity : bdryDist d x < r/4))] with y hy
    exact (ho y).mp hy
  rw [tsupport,hs]
  have hcl := closure_minimal (show {x | bdryDist d x < r/2} ⊆ {x | bdryDist d x ≤ r/2} from
    fun z h => (show bdryDist d z < r/2 from h).le) (isClosed_le hc continuous_const)
  exact fun _ hx => lt_of_le_of_lt (show _ ≤ r/2 from hcl hx) (by linarith)

lemma fixed (hd : Geometry d) : ∃ q, Defining d q ∧
    ∀ x ∈ frontier d.Ω, ‖gradient q x‖ = 1 := by
  obtain ⟨r,hr⟩ := wall_exists hd
  obtain ⟨f,hf,hb,ho,hs⟩ := collar_cut d hr.pos
  let q : Field N := fun z => -(f z * depth d z) - (1-f z)
  have hq : Smooth d.closed q := by
    intro x _
    by_cases hx : x ∈ tsupport f
    · exact (hf.contDiffAt.mul (hr.regular hd (hs _ hx)).1.snd).neg.sub
        (contDiffAt_const.sub hf.contDiffAt)
    have he : q =ᶠ[𝓝 x] fun _ => (-1:ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [q,hy]
    exact contDiffAt_const.congr_of_eventuallyEq he
  have he (x) (hx : x ∈ frontier d.Ω) : q =ᶠ[𝓝 x] fun z => -depth d z := by
    filter_upwards [ho x hx] with y hy
    simp [q,hy]
  have hu (x) (hx : x ∈ frontier d.Ω) : ‖gradient q x‖ = 1 := by
    have h₀ : bdryDist d x < r := (infDist_zero_of_mem hx).trans_lt hr.pos
    have hg := (hr.regular hd h₀).2
    have hh : gradient q x = -gradient (depth d) x := by
      apply (InnerProductSpace.toDual ℝ (E N)).injective
      rw [map_neg,toDual_gradient,toDual_gradient,(he x hx).fderiv_eq,fderiv_fun_neg]
    rw [hh,norm_neg,hg,inward_norm hd (foot_info hd x).1]
  refine ⟨q,⟨hq,?_,?_⟩,hu⟩
  · intro x hx
    by_cases hz : x ∈ tsupport f
    · have hp := (hr.positive hd (hs x hz)).mp hx
      have h := hb x
      dsimp only [q]
      rcases h.2.eq_or_lt with hh|hh
      · simpa [hh] using neg_neg_of_pos hp
      linarith [mul_nonneg h.1 hp.le]
    simp [q,image_eq_zero_of_notMem_tsupport hz]
  intro x hx
  have hz : depth d x = 0 := congrArg Prod.snd (coords_base hd hx)
  have hc : Continuous (bdryDist d) := continuous_infDist_pt _
  have h₀ : bdryDist d x < r := (infDist_zero_of_mem hx).trans_lt hr.pos
  refine ⟨(hq x (frontier_subset_closure hx)).differentiableAt (by simp),
    (he x hx).eq_of_nhds.trans (by simp [hz]),norm_ne_zero_iff.mp ((hu x hx).trans_ne one_ne_zero),?_⟩
  filter_upwards [he x hx,hc.continuousAt.eventually (Iio_mem_nhds h₀)] with y hy hy'
  rw [hy,neg_neg_iff_pos]
  exact hr.positive hd hy'

end Corner.Coast
