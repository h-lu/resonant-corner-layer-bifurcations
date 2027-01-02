module
public import Resonant.SurfacePDE.Tensor

@[expose] public noncomputable section
namespace Corner.SurfacePDE
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open TauCeti TauCeti.PDE
open Flatten (Endo asMatrix op_matrix euclid metric near_bounds)
open Elliptic (Mat Form)
open SurfaceSpec (DataSet μ)
open SurfaceLift (bump Chain Couple)
open Locality (band strip strip_compact strip_sub strip_domain band_sub band_open)
variable {T₀ : Collar B.d} {s : DataSet B a V ρ} {u₀ : Space B.hd}

lemma regular (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface)
    (ht : |t| < T.R) :
    ContDiffAt ℝ ∞ (tensor T) (d.atR y t) ∧
    ∀ q : Field N, ContDiffAt ℝ ∞ q y → ContDiffAt ℝ ∞ (mass T q) (d.atR y t) := by
  obtain ⟨_,hρ,hπ,_⟩ := T.local_info _ (RefBuild.atR_mem hd hy ht)
  obtain ⟨h₁,h₂⟩ := T.inverse _ hy _ ht
  have h := hπ.prodMk hρ
  have he : (fun z => (T.π z,T.ρ z)) (d.atR y t) = (y,t) := by simp only [h₁,h₂]
  have hj := (jac_reg hd hy t).inv (Tube.jac_pos hd T hy ht).ne'
  have hm := (metric_smooth N).contDiffAt.comp (y,t) (shift_smooth hd hy t)
  rw [← he] at hj hm
  have hj' := hj.comp (f := fun z => (T.π z,T.ρ z)) (d.atR y t) h
  let : IsBoundedSMul ℝ (Form N) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Form N)
  exact ⟨hj'.smul (hm.comp (f := fun z => (T.π z,T.ρ z)) (d.atR y t) h), fun q hq =>
    hj'.mul ((show ContDiffAt ℝ ∞ q (T.π (d.atR y t)) from by rwa [h₂]).comp _ hπ)⟩

structure Zone (B : Sheet N) (T : Collar B.d) (χ : Line) where
  r : ℝ
  pos : 0 < r
  small : r < B.d.r₀
  cut : Cut χ B.d.r₀
  flat : ∀ t ∈ Icc (-r) r, χ =ᶠ[𝓝 t] (fun _ => 1)
  near : ∀ x ∈ strip B.d B.D r, ‖tensor T x - euclid N‖ ≤ 1/2

lemma zone (B : Sheet N) (T : Collar B.d) (hc : Cut χ B.d.r₀) :
    Nonempty (Zone B T χ) := by
  let S := {p : ℝ × E N | ‖tensor T (B.d.atR p.2 p.1) - euclid N‖ ≤ 1/2}
  have hi : ({0}:Set ℝ) ×ˢ B.D ⊆ interior S := by
    rintro ⟨_,y⟩ ⟨rfl,hy⟩
    have hm := B.label.1 hy
    have hx := (regular B.hd T hm (t := 0) (by simpa using hc.1.trans T.radius)).1
    have hp := (RefBuild.atR_smooth B.hd hm 0).continuousAt.comp (f := Prod.swap) (x := ((0:ℝ),y))
      (continuousAt_snd.prodMk_nhds continuousAt_fst)
    apply mem_interior_iff_mem_nhds.mpr
    have hh := hx.continuousAt.comp (f := fun p : ℝ × E N => B.d.atR p.2 p.1)
      (x := ((0:ℝ),y)) hp
    have hh' := Metric.tendsto_nhds.mp hh (1/2) (by norm_num)
    simp only [Function.comp_apply,Data.atR,zero_smul,add_zero,at_zero B.hd T hm] at hh'
    filter_upwards [hh'] with p hp'
    exact le_of_lt (by rw [dist_eq_norm] at hp'; exact hp')
  obtain ⟨U,F,hu,_,h₀,hF,he⟩ := generalized_tube_lemma isCompact_singleton B.compact
    isOpen_interior hi
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hu.mem_nhds (h₀ rfl)) (inter_mem
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr
        (show {t | χ t = 1} ∈ 𝓝 (0:ℝ) from hc.2.2.1)))
      (gt_mem_nhds hc.1)))
  have hh : Icc (-r) r ⊆ closedBall (0:ℝ) r := by
    intro t ht
    simpa only [mem_closedBall,dist_zero_right,Real.norm_eq_abs] using abs_le.mpr ht
  refine ⟨r,hr,(hr' (hh (right_mem_Icc.mpr (by linarith)))).2.2,hc,
    fun t ht => mem_interior_iff_mem_nhds.mp (hr' (hh ht)).2.1,?_⟩
  rintro _ ⟨y,hy,t,ht,rfl⟩
  exact interior_subset (he (show (t,y) ∈ U ×ˢ F from ⟨(hr' (hh ht)).1,hF hy⟩))

end Corner.SurfacePDE
