module
public import Resonant.FibreSolve.Correction
public import Resonant.FibreSite.Assembly

@[expose] public noncomputable section
namespace Corner.FibreDone
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u V₀ w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}
open FibreAction Away LogBounds OrbitJet
variable {ι : Type} {R : Regime ι} {V : Family N} {v : Normal}
  {D : Set (E N)} {δ : Data (k+1)} {Γ : Set (E (k+1))}
  {Y : Family (k+1+j)} {R₀ : Regime ℝ} {ℓ : ι → ℝ} {L K : ℝ}
  {G : Symmetries B} {F : ι → Field N} {W : ι → X B}
open Isolate Locality
open DirectTransfer (embed density_jets constant_rate)
open FibreVolume (norming)
open FibreBase Mixed
open Rotation (ray section_eq)
open FibreGauge (gain gain_smooth)
variable {d : Data N} {d' : Data m} {Φ : E m → E N}
  {T : ι → Field (k+1+j)} {Z₀ : ι → Field (k+1)}
  {A : Base (k+1)} {b₀ : Bool}
variable {Y₀ : Field (k+1+j)}
  {b₁ : Field (k+1)} {a₁ : E (k+1)} {x₁ : E (k+1+j)}
open FibreSpectrum (FamilyOf)
open LogMask (Localized)
open TubeChart FibrePull Coverage FibreSpectrum
variable {hp : HalfSpace A.d} {ha : Geometry (rotated A.d j r)} {β₀ : Weight A}
  {Γ₀ : Set (E (k+1))} {m₀ : ℕ} {P₀ : Feet (k+1) m₀} {𝓜 : Fin m₀ → Cylinder}
open FibreSolve (Corrected)
open FibreScale (residualIn)
open SlowScale (Decides)
variable {A₁ : ι → X B} {c₁ : Field N}


lemma regular (ht : Crossing.At B U h) :
    Smooth B.d.closed (residual B.d U h) := fun _ hy => joint_slice (RankOne.residual_joint ht hy)

lemma classical (ht : Crossing.At B U h)
    (he : Acts h (ref B U h) w (-(FibreSolve.res B U h + w ^ 2))) :
    ∃ f : Field N, ClassicalField B.d f ∧ Reduce.Realizes B f w ∧ Solves B.d h (lift U h f) := by
  obtain ⟨g,hg,hw⟩ := he.first ht.pos
  have hp := RankOne.res_real ht
  let z := fun x => -(residual B.d U h x + (g x)^2)
  have hs : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 z x :=
    fun _ hx => (((regular ht _ hx).of_le (by simp)).add (hg.contDiffAt.pow 2)).neg
  have hz : Reduce.Realizes B z (-(FibreSolve.res B U h + w ^ 2)) :=
    fun x => congrArg Neg.neg ((hp.add (power_real hw 2)) x)
  obtain ⟨f,hf,hr,_⟩ := he.classical ht.pos ht.field (ref_real ht) hs hz
  obtain ⟨A⟩ := resolution B ht.pos ht.field
  refine ⟨f,hf,hr,?_⟩
  have ha : A.base = ref B U h := ContinuousMap.ext (ref_real ht)
  rw [compatible (A := A) hp hf hr,ha]
  exact he

lemma exact_field (H : Prepared G U R) (he : Corrected R G U) (K : ℝ) :
    ∀ᶠ i in R.l, ∃ f, Solves B.d (R.h i) f ∧ SupLE B.d (f - U (R.h i)) (R.h i ^ K) ∧
      ∃ u ∈ G.fixed, Reduce.Realizes B f u := by
  obtain ⟨W,hw,hW⟩ := he
  filter_upwards [R.scale,H.regular,H.fixed,hw K,hW] with i hi ht hf hh ⟨hs,ha⟩
  obtain ⟨f,_,hrep,he⟩ := classical ht ha
  refine ⟨_,he,?_,_,G.fixed.add_mem hf (G.fixed.smul_mem _ hs),(ref_real ht).add (hrep.smul _)⟩
  intro x hx
  rw [lift,add_sub_cancel_left,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hi.1,
    hrep ⟨x,hx⟩,← Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hi.2).trans
    (((W i).norm_coe_le_norm _).trans hh)

end Corner.FibreDone
