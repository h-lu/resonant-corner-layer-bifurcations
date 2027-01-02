module
public import Resonant.FibrePull.Defect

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
open FibreSpectrum (FamilyOf)
open LogMask (Localized)

abbrev weightUp (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r)) (β : Weight A) :=
  liftWeight hp ha β.field β.smooth β.pos

variable {hp : HalfSpace A.d} {ha : Geometry (rotated A.d j r)} {β₀ : Weight A}
  {Γ₀ : Set (E (k+1))} {W₀ : ι → X (domain ha)}

lemma localize (hj : 1 ≤ j) (hd : Label A.d Γ₀)
    (H : Prepared (rotations ha) (sectionRef k j Y) R)
    (hs : LogTail.Safe (weightUp hp ha β₀) (sectionRef k j Y) (quotient (k+1) j ⁻¹' Γ₀) L)
    (hm : Modes (weightUp hp ha β₀) (sectionRef k j Y) R (norming k j) L ℓ W₀ T)
    (hf : ∀ᶠ i in R.l, W₀ i ∈ (rotations ha).fixed) (hb : 0 < b) :
    ∃ Z₀, Localized R β₀ (background k j Y) Γ₀ b ℓ (fun i => down k j (T i)) Z₀ := by
  have hl := constant_rate (S := L) (hm.level.mono fun _ h => (Real.norm_eq_abs _).le.trans h)
  have he := hm.flat H (Rotation.preimage_label hp hj hd r) hs (show 0 < b/4 by positivity)
  have ht := exterior A.ok hp hd he
  have hg (n) : Spatial R false (rotated A.d j r) n T :=
    (hm.jets H n).spatial hm.reg hm.rep
  refine cutoff hd hb (potential hp H hl β₀) ?_ (hm.reg.mono fun _ hi => smooth hp hi)
    (jets hp ha hm.reg hg) ht
  filter_upwards [hm.mode,hf,hm.rep,hm.reg,R.pos] with i hi hf' hr ht' hh x hx
  have hx' := subset_closure hx
  apply (mul_eq_zero.mp (show β₀.field x ^ 2 * _ = 0 from ?_)).resolve_left
    (pow_ne_zero _ (β₀.pos x hx').ne')
  rw [LogMask.defect_eq β₀ _ hh _ _ hx',sub_eq_zero]
  exact eigen ha hp hh ((fixed_iff hr).mp hf') ht' hi hx

lemma paired (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r)) (β₀ : Weight A)
    {f g : Field (k+1+j)} (hf : Rotary.Fixed A.d j r f) (hg : Rotary.Fixed A.d j r g)
    (hs : Smooth (rotated A.d j r).closed f) (ht : Smooth (rotated A.d j r).closed g)
    (h : ℝ) :
    weighted A.d β₀.field (density (k+1)) h (down k j f) (down k j g) =
      weighted (rotated A.d j r) (weightUp hp ha β₀).field (norming k j) h f g := by
  have hc : ContinuousOn (down k j f) A.d.closed :=
    fun _ hx => (smooth hp hs _ hx).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (down k j g) A.d.closed :=
    fun _ hx => (smooth hp ht _ hx).continuousAt.continuousWithinAt
  rw [← FibreVolume.paired A.ok hp ha β₀.smooth β₀.pos hc hc']
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ha.isOpen.measurableSet] with x hx
  rw [recover hp hf (subset_closure hx),recover hp hg (subset_closure hx)]
  rfl

def Samples (β : Weight B) (U : Family N) (D : Set (E N)) (R : Regime ι)
    (b : ℝ) (l : ι → Fin n → ℝ) :=
  ∃ f g : Fin n → ι → Field N,
    (∀ p, Localized R β U D b (fun i => l i p) (f p) (g p)) ∧
    (∀ p, ∀ᶠ i in R.l, Smooth B.d.closed (f p i)) ∧
    ∀ p q, ∀ᶠ i in R.l, weighted B.d β.field (density N) (R.h i) (f p i) (f q i) =
      if p = q then 1 else 0

theorem samples (hj : 1 ≤ j) (hd : Label A.d Γ₀)
    (H : Prepared (rotations ha) (sectionRef k j Y) R)
    (hs : LogTail.Safe (weightUp hp ha β₀) (sectionRef k j Y) (quotient (k+1) j ⁻¹' Γ₀) L)
    {l : ι → Fin n → ℝ} {w : ι → Fin n → X (domain ha)}
    {y : ι → Fin n → Field (k+1+j)}
    (hm : ∀ᶠ i in R.l, FamilyOf (rotations ha) (weightUp hp ha β₀) (sectionRef k j Y)
      (norming k j) (R.h i) L (l i) (w i) (y i)) (hb : 0 < b) :
    Samples β₀ (background k j Y) Γ₀ R b l := by
  have hf (p) := hm.mono fun _ hi => hi.fixed p
  have he (p) : Modes (weightUp hp ha β₀) (sectionRef k j Y) R (norming k j) L
      (fun i => l i p) (fun i => w i p) (fun i => y i p) :=
    ⟨R.down.eventually (large k j),hm.mono fun _ hi => hi.level p,hm.mono fun _ hi => hi.mode p,
      hm.mono fun _ hi => hi.reg p,hm.mono fun _ hi => hi.rep p⟩
  choose g hg using fun p => localize hj hd H hs (he p) (hf p) hb
  refine ⟨_,g,hg,fun p => hm.mono fun _ hi => smooth hp (hi.reg p),fun p q => ?_⟩
  filter_upwards [hm] with i hi
  rw [paired hp ha β₀ ((fixed_iff (hi.rep p)).mp (hi.fixed p))
    ((fixed_iff (hi.rep q)).mp (hi.fixed q)) (hi.reg p) (hi.reg q)]
  exact hi.gram _ _

end Corner.FibrePull
