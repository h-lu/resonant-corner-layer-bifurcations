module
public import Resonant.SurfacePDE.Recover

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
variable (Z : Zone B T₀ χ)
open scoped Distributions

namespace Zone

lemma limit (h : Chain B T₀ χ ξ u₀) (hq : Smooth B.D q) (hg : ContinuousOn g Z.slab)
    (hu : ⇑(J B.hd u₀) =ᵐ[volume.restrict Z.slab] g) :
    surfacePair B.D q (average B.d (Z.r/2) g) = Z.r * surfacePair B.D q (B.J ξ) := by
  obtain ⟨v,hv⟩ := Z.pairing hq
  have hi := Surface.mem B.hd B.label (Surface.c2 hq).cont
  let w := hi.toLp _
  have hw : ⇑w =ᵐ[μ B] q := hi.coeFn_toLp
  have he (i) : ⟪v,J B.hd (h.lifted i)⟫ = Z.r * ⟪w,B.J (h.state i)⟫ := by
    have hn := (h.read i)
    rw [hv _ _ (SurfaceLift.smooth B.hd B.label T₀ Z.cut hn.1.1).continuous.continuousOn
      (by rw [J_val]; exact ae_restrict_of_ae_restrict_of_subset Z.slab_dom hn.2.1),
      Z.on_core,SurfaceSpec.pair (B := B) hw (v := B.J (h.state i)) hn.1.2.1]
  rw [← hv _ _ hg hu,← SurfaceSpec.pair (B := B) hw (v := B.J ξ) EventuallyEq.rfl]
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.inner (((J B.hd).continuous.tendsto _).comp h.target))
    ((tendsto_const_nhds.inner ((B.J.continuous.tendsto _).comp h.origin)).const_mul _)
    (Eventually.of_forall he)

lemma represent (h : Chain B T₀ χ ξ u₀) (hg : ContDiffOn ℝ ∞ g Z.O)
    (hu : ⇑(W1p.value (W1p.restrictL Z.domain u₀)) =ᵐ[volume.restrict (Z.O : Set (E N))] g) :
    ∃ f, Smooth B.D f ∧ ⇑(B.J ξ) =ᵐ[μ B] f := by
  have hb : ⇑(J B.hd u₀) =ᵐ[volume.restrict Z.slab] g := by
    rw [J_val]
    exact ae_restrict_of_ae_restrict_of_subset Z.smaller
      ((W1p.value_restrictL_ae Z.domain u₀).symm.trans hu)
  let f := average B.d (Z.r/2) g
  have hf : Smooth B.D f := avg_smooth B.hd B.label (fun _ hx =>
    hg.contDiffAt (Z.O.isOpen.mem_nhds (Z.smaller hx)))
  have he (q : Field N) (hq : ContDiff ℝ ∞ q) :
      surfacePair B.D q f = Z.r * surfacePair B.D q (B.J ξ) :=
    Z.limit h (fun _ _ => hq.contDiffAt) (hg.continuousOn.mono Z.smaller) hb
  have := B.finite
  have hi := Surface.mem B.hd B.label (Surface.c2 hf).cont
  have hj := Lp.memLp (B.J ξ)
  have hm : MemLp (fun x => f x - Z.r * B.J ξ x) 2 (μ B) := hi.sub (hj.const_mul _)
  have hz : (fun x => f x - Z.r * B.J ξ x) =ᵐ[μ B] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hm.integrable (by norm_num)).locallyIntegrable ?_
    intro q hq _
    have hq' := Surface.mem B.hd B.label hq.continuous.continuousOn
    simp only [smul_eq_mul,mul_sub,mul_left_comm (q _) Z.r]
    erw [integral_sub (hq'.integrable_mul hi) ((hq'.integrable_mul hj).const_mul Z.r),
      integral_const_mul]
    exact sub_eq_zero.mpr (he q hq)
  refine ⟨fun x => f x / Z.r,fun x hx => (hf x hx).div_const _,?_⟩
  filter_upwards [hz] with x hx
  exact (eq_div_iff Z.pos.ne').mpr ((mul_comm _ _).trans (sub_eq_zero.mp hx).symm)

end Zone

lemma regularity (he : s.Eigen l ξ) : ∃ f, B.Reads ξ f ∧ Smooth B.D f := by
  obtain ⟨T⟩ := Outside.collar B.hd
  obtain ⟨χ,hχ⟩ := RefBuild.cut_exists B.hd.tube.1
  obtain ⟨Z⟩ := zone B T hχ
  obtain ⟨u,⟨h⟩⟩ := SurfaceLift.build hχ T ξ
  obtain ⟨g,hg,hu⟩ := Z.solution (shift_reg s l) (Z.equation h he)
  obtain ⟨f,hf,hr⟩ := Z.represent h hg hu
  exact ⟨f,s.identify hr (Surface.c2 hf),hf⟩

end Corner.SurfacePDE
