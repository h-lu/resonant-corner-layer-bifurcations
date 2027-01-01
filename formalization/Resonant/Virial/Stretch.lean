module
public import Resonant.Virial.Mask
public import Resonant.Reference.Preliminary
public import Resonant.Counting.Energy

@[expose] public noncomputable section
namespace Corner.Virial
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Counting Physical
variable {A K c a t s : ℝ} {u z : E N} {D : Set (E N)} {U : Family N}
    {f g φ : Field N} {W : Coeff N} {v : Normal} {X : E N → E N}
open RefBuild Outside
variable {T : Collar d} {χ : Line} {B : ℝ}

def stretch (T : Collar d) (χ : Line) (r : ℝ) (x : E N) : E N :=
  if x ∈ region T then factor χ r (T.ρ x) • gradient T.ρ x else 0

lemma stretch_germ (hx : x ∈ region T) (χ : Line) (r : ℝ) :
    stretch T χ r =ᶠ[𝓝 x] fun z => factor χ r (T.ρ z) • gradient T.ρ z :=
  ((region_open T).eventually_mem hx).mono fun _ he => ite_eq_left he

lemma stretch_support (T : Collar d) (hg : Mask χ K) (hr : 0 < r) (ht : r ≤ d.r₀) :
    tsupport (stretch T χ r) ⊆ band d := by
  intro x hx
  have he : infDist x d.surface ≤ r := by
    by_contra! hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [(continuous_infDist_pt d.surface).continuousAt (Ioi_mem_nhds hn)] with y hy
    by_cases hc : y ∈ region T
    · have h : 1 ≤ |T.ρ y/r| := by
        rw [abs_div,abs_of_pos hr,le_div_iff₀ hr,one_mul,
          (T.local_info _ hc).2.2.2.2.2.1]
        exact (show r < infDist y d.surface from hy).le
      simp [stretch,hc,factor,hg.out _ h]
    simp [stretch,hc]
  exact ⟨subset_closure (T.local_info _ (he.trans_lt (ht.trans_lt T.radius))).1,he.trans ht⟩

lemma band_in (T : Collar d) : band d ⊆ d.Ω :=
  fun _ hx => (T.local_info _ (band_region T hx)).1

lemma normal_reg' (hx : x ∈ region T) : ContDiffAt ℝ 1 (gradient T.ρ) x :=
  smooth_grad ((coord_smooth T x hx).of_le (by simp))

lemma unit (hd : Geometry d) (hx : x ∈ region T) : ‖gradient T.ρ x‖ = 1 := by
  rw [normal_distance hd hx,normal_norm hd (foot_mem hx)]

lemma stretch_reg (T : Collar d) (hg : Mask χ K) (hr : 0 < r) (ht : r ≤ d.r₀) :
    ContDiff ℝ 1 (stretch T χ r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ region T
  · have hp : ContDiffAt ℝ 1 T.ρ x := (coord_smooth T x hx).of_le (by simp)
    have hd := (hg.reg.contDiffAt (x := T.ρ x/r)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    exact ((((hd.comp x (hp.div_const r)).mul hp).smul
      (normal_reg' hx))).congr_of_eventuallyEq (stretch_germ hx χ r)
  exact (contDiffAt_const (c := (0:E N))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp fun h => hx (band_region T (stretch_support T hg hr ht h)))

lemma stretch_d (hg : Mask χ K) (hx : x ∈ region T) (r : ℝ) (u : E N) :
    fderiv ℝ (stretch T χ r) x u =
      factor χ r (T.ρ x) • fderiv ℝ (gradient T.ρ) x u +
      (change χ (T.ρ x/r) * ⟪gradient T.ρ x,u⟫) • gradient T.ρ x := by
  have ht := (hg.derivative (T.ρ x) r).comp_hasFDerivAt x
    ((coord_smooth T x hx).differentiableAt (by simp)).hasFDerivAt
  have hn := ((normal_reg' hx).differentiableAt (by decide)).hasFDerivAt
  erw [(stretch_germ hx χ r).fderiv_eq,(ht.smul hn).fderiv]
  simp [inner_gradient_left]

end Corner.Virial
