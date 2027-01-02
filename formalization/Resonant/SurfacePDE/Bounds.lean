module
public import Resonant.SurfacePDE.Zone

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

namespace Zone
abbrev I := Icc (-Z.r) Z.r
def O : Opens (E N) := ⟨band B.d B.D Z.r,band_open B.hd B.label Z.small⟩
abbrev K := strip B.d B.D Z.r
lemma sub : (Z.O : Set (E N)) ⊆ Z.K := band_sub le_rfl
lemma domain : Z.O ≤ B.hd.openSet := Z.sub.trans (strip_domain B.hd B.label Z.small)
lemma compact : IsCompact Z.K := strip_compact B.hd B.label Z.r

lemma win (ht : t ∈ Z.I) : t ∈ window B.d := abs_le.mp ((abs_le.mpr ht).trans Z.small.le)

lemma smooth (hq : Smooth B.D q) (hx : x ∈ Z.K) :
    ContDiffAt ℝ ∞ (tensor T₀) x ∧ ContDiffAt ℝ ∞ (mass T₀ q) x := by
  obtain ⟨y,hy,t,ht,rfl⟩ := hx
  have hh := regular B.hd T₀ (B.label.1 hy) (short T₀ (Z.win ht))
  exact ⟨hh.1,hh.2 q (hq _ hy)⟩

lemma bounds (hq : Smooth B.D q) : Elliptic.Bounds Z.O (matrix T₀) (mass T₀ q) := by
  have hop : (fun x => matrixBilinearForm (matrix T₀ x)) = tensor T₀ :=
    funext fun x => op_matrix _
  have hl : LocallyLipschitzOn Z.K (tensor T₀) := by
    intro x hx
    obtain ⟨M,S,hs,hM⟩ := ((Z.smooth hq hx).1.of_le (m := 1) (by simp)).exists_lipschitzOnWith
    exact ⟨M,S,mem_nhdsWithin_of_mem_nhds hs,hM⟩
  obtain ⟨M,hM⟩ := hl.exists_lipschitzOnWith_of_compact Z.compact
  have hv : ContinuousOn (mass T₀ q) Z.K := fun x hx =>
    (Z.smooth hq hx).2.continuousAt.continuousWithinAt
  let : PseudoMetrizableSpace (Mat N) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin N → Fin N → ℝ))
  have hm := continuousOn_of_continuousOn_matrixBilinearForm (a := matrix T₀)
    (s := (Z.O : Set (E N))) (by rw [hop]; exact hM.continuousOn.mono Z.sub)
  refine ⟨⟨1/2,2,?_⟩,hm.aestronglyMeasurable Z.O.isOpen.measurableSet,
    (hv.mono Z.sub).aestronglyMeasurable Z.O.isOpen.measurableSet,?_,
    ⟨M,by rw [hop]; exact hM.mono Z.sub⟩⟩
  · rw [uniformlyEllipticOn_iff]
    refine ⟨by norm_num,by norm_num,fun x hx => ⟨fun v => ?_,fun v w => ?_⟩⟩
    · rw [← matrixBilinearForm_self,matrix,op_matrix]
      exact (near_bounds _ (Z.near x (Z.sub hx))).1 v
    · rw [← matrixBilinearForm_apply,matrix,op_matrix]
      exact (near_bounds _ (Z.near x (Z.sub hx))).2 v w
  obtain ⟨C,hC⟩ := Z.compact.exists_bound_of_continuousOn hv
  exact ⟨C,fun x hx => hC x (Z.sub hx)⟩

lemma solution (hq : Smooth B.D q) {u : Elliptic.W Z.O}
    (he : Elliptic.Equation (matrix T₀) (mass T₀ q) u) :
    ∃ g, ContDiffOn ℝ ∞ g Z.O ∧ ⇑(W1p.value u) =ᵐ[volume.restrict (Z.O : Set (E N))] g := by
  have hb := Z.bounds hq
  obtain ⟨l,L,h⟩ := hb.elliptic
  apply h.exists_contDiffOn_ae_eq_of_energyFormH1_eq_mul_inner (Omega := Z.O)
    (b := 0) _ contDiffOn_const _ hb.integrand (kappa := 0)
  · intro v
    rw [zero_mul]
    exact he v
  · intro i j x hx
    exact (((Z.smooth hq (Z.sub hx)).1.clm_apply (contDiffAt_const (c := standard i))).clm_apply
      (contDiffAt_const (c := standard j))).contDiffWithinAt
  · exact fun x hx => (Z.smooth hq (Z.sub hx)).2.contDiffWithinAt

end Zone

end Corner.SurfacePDE
