module
public import Resonant.FibrePull.Exterior

@[expose] public noncomputable section
namespace Corner.FibrePull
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
variable {ha : Geometry (rotated δ j r)} {Y₀ : Field (k+1+j)}
  {b₁ : Field (k+1)} {a₁ : E (k+1)} {x₁ : E (k+1+j)}

abbrev background (k j : ℕ) (Y : Family (k+1+j)) :=
  FibreGauge.corrected j (sectionValue k j Y)

lemma slice (hp : HalfSpace A.d) {ha : Geometry (rotated A.d j r)}
    (hi : Crossing.At (domain ha) (sectionRef k j Y) h) : Smooth A.d.closed (sectionValue k j Y h) := by
  intro a hx
  have hs := Isolate.joint_slice (hi.smooth _ (enters hp hx j r))
  refine (hs.comp (f := ray (Rotation.pole j)) a
    (ray (Rotation.pole j)).contDiff.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(Rotation.tau_smooth k).continuous.continuousAt.eventually
    (lt_mem_nhds (hp _ hx))] with y hy
  simp only [sectionRef,retract,sectionMap,Function.comp_apply,sectionValue,
    section_eq (Rotation.pole_norm j) (le_of_lt hy)]

lemma compare {u : X B} {v : X A}
    (h : ∀ x, ∃ y, v x = u y) : ‖v‖ ≤ ‖u‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg u)]
  intro x
  obtain ⟨y,hy⟩ := h x
  rw [hy]
  exact u.norm_coe_le_norm _

lemma field (hp : HalfSpace A.d) {ha : Geometry (rotated A.d j r)}
    (H : Prepared (rotations ha) (sectionRef k j Y) R) :
    Cost R false (fun i => Away.trace A (sectionValue k j Y (R.h i))) := by
  apply Cost.of_le (H.growth 0).value
  filter_upwards [H.regular] with i hi
  have hr := slice hp hi
  apply compare (B := domain ha)
  intro a
  rw [← Away.trace_eq A hr]
  have he := ref_real hi ⟨_,enters hp a.2 j r⟩
  simp only [sectionRef,retract,sectionMap,Function.comp_apply,
    section_eq (Rotation.pole_norm j) (hp _ a.2).le] at he
  exact ⟨_,he⟩

lemma potential (hp : HalfSpace A.d) {ha : Geometry (rotated A.d j r)}
    (H : Prepared (rotations ha) (sectionRef k j Y) R) (hl : Cost R false ℓ)
    (β : Weight A) :
    Cost (onSet R A.d.Ω) false
      (Locality.eval (fun i => LogTail.shifted β (background k j Y) (R.h i) (ℓ i))) := by
  have he : Smooth A.d.closed (FibreGauge.extra j) :=
    fun _ hx => FibreGauge.extra_smooth j (hp _ hx)
  have ht : Cost R false (fun i => 2 / R.h i) := by
    simpa only [div_eq_mul_inv,pow_one] using (Cost.const R (2:ℝ)).mul (invPow R 1)
  have hg := ((((field hp H).sub (Cost.const R (mean A))).smul ht).add
    ((Cost.const R (Away.trace A (FibreGauge.extra j))).smul (Cost.pow R 2))).sub
    ((Cost.const R β.density).smul hl)
  refine point_cost subset_closure ?_ hg
  filter_upwards [H.regular] with i hi x
  have hr := slice hp hi
  rw [LogTail.shifted,background,FibreGauge.potential hi.pos.ne']
  simp only [ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,← Away.trace_eq A hr x,← Away.trace_eq A he x,Weight.den]
  change _ = 2 / R.h i * (sectionValue k j Y (R.h i) x - A.d.p x) + _ - _
  unfold Z
  ring

end Corner.FibrePull
