module
public import Resonant.FibreTrial.Width
public import Resonant.PacketTrial.Mode

@[expose] public noncomputable section
namespace Corner.FibreTrial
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
open PacketLift
variable {V₁ : Family (k+1)} {f₁ f₂ : Field (k+1)}
  {g₁ g₂ g₃ : ι → Field (k+1)} {u₁ u₂ : Packet m₀}
  {U₁ U₂ : ι → Packet m₀} {S : Meridian.Scale}
open PacketBounds
set_option linter.concreteInstances false


def turned (ha : Geometry (rotated δ j r)) (f : Field (k+1)) :=
  Away.trace (domain ha) (FibreGauge.embed j f)

lemma projected (hp : HalfSpace δ) (hx : x₁ ∈ (rotated δ j r).closed) :
    quotient (k+1) j x₁ ∈ δ.closed := by rwa [Rotation.closed hp] at hx

lemma regular (hp : HalfSpace δ) (hs : Smooth δ.closed f₁) :
    Smooth (rotated δ j r).closed (FibreGauge.embed j f₁) := by
  intro x hx
  have hy := projected hp hx
  exact ((gain_smooth j (hp _ hy)).mul (hs _ hy)).comp x (Rotation.smooth (hp _ hy))

lemma rep (hp : HalfSpace δ) {ha : Geometry (rotated δ j r)} (hs : Smooth δ.closed f₁) :
    Reduce.Realizes (domain ha) (FibreGauge.embed j f₁) (turned ha f₁) :=
  Away.trace_eq _ (regular hp hs)

lemma invariant (hp : HalfSpace δ) {ha : Geometry (rotated δ j r)} (hs : Smooth δ.closed f₁) :
    turned ha f₁ ∈ (rotations ha).fixed :=
  (fixed_iff (rep hp hs)).2 (embed_fixed f₁ r j)

abbrev Size (R : Regime ι) (b : Bool) (B : Base N) (w : ι → X B) := Cost R b w

lemma point_size {w : ι → X B} {a : ι → ℝ} (hc : Rate R b₀ a)
    (hs : ∀ᶠ i in R.l, ∀ x : B.d.closed, ‖w i x‖ ≤ a i) : Size R b₀ B w := by
  apply Cost.of_le hc
  filter_upwards [hs] with i hi
  obtain ⟨x,hx⟩ := B.ok.interior_nonempty
  exact (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hi ⟨x,subset_closure hx⟩))).2 hi

lemma along {g : ι → Field N} {z : ι → Field m} {C : Base m} {Φ : E m → E N}
    (hΦ : MapsTo Φ C.d.closed B.d.closed) (hp : Smooth B.d.closed f)
    (hs : ∀ᶠ i in R.l, Smooth B.d.closed (g i))
    (hc : Spatial R b₀ B.d 0 g) (hh : ∀ᶠ i in R.l, Smooth C.d.closed (z i))
    (he : ∀ i x, z i x = f (Φ x) * g i (Φ x)) :
    Size R b₀ C (fun i => Away.trace C (z i)) := by
  have hf := hc.cost (B := B) (u := fun i => Away.trace B (g i)) (hs.mono fun _ h => Away.trace_eq B h)
  have ha : Rate R b₀ (fun i => ‖Away.trace B f‖ * ‖Away.trace B (g i)‖) :=
    Rate.prod (Cost.const R (Away.trace B f)) hf (Eventually.of_forall fun _ => norm_nonneg _)
  refine point_size ha ?_
  filter_upwards [hs,hh] with i hi hi' y
  let a : B.d.closed := ⟨_,hΦ y.2⟩
  rw [← Away.trace_eq C hi' y,he]
  have h₁ : ‖f (Φ y)‖ ≤ ‖Away.trace B f‖ :=
    (congrArg norm (Away.trace_eq B hp a)).le.trans ((Away.trace B f).norm_coe_le_norm a)
  have h₂ : ‖g i (Φ y)‖ ≤ ‖Away.trace B (g i)‖ :=
    (congrArg norm (Away.trace_eq B hi a)).le.trans ((Away.trace B (g i)).norm_coe_le_norm a)
  exact (norm_mul_le ..).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _))

lemma cost (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (hs : ∀ᶠ i in R.l, Smooth A.d.closed (g₁ i))
    (hc : Spatial R b₀ A.d 0 g₁) : Size R b₀ (domain ha) (fun i => turned ha (g₁ i)) :=
  along (B := A) (C := domain ha) (Φ := quotient (k+1) j) (f := gain j)
    (z := fun i => FibreGauge.embed j (g₁ i))
    (fun _ hx => projected hp hx) (fun _ hx => gain_smooth j (hp _ hx))
    hs hc (hs.mono fun _ h => regular hp h) (fun _ _ => rfl)

lemma classical (hp : HalfSpace A.d) (H : AxialRange v A.d Γ₀ V₁ P₀ 𝓜 b₁ ε)
    (hf : Raised A.d Γ₀ P₀ 𝓜 ε h u₁ f₁) :
    ClassicalField (rotated A.d j r) (FibreGauge.embed j f₁) := by
  apply (Rotation.classical_iff A.ok hp _ r j).mpr
  refine ⟨fun _ hx => ((gain_smooth j (hp _ hx)).mul hf.smooth.contDiffAt).of_le (by simp),
    fun x hx v _ => ?_⟩
  rw [A.ok.isOpen.frontier_eq] at hx
  have he := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport f₁ from
    fun hc => hx.2 (hf.axial_interior H hc))
  have hz : (fun a => gain j a * f₁ a) =ᶠ[𝓝 x] 0 := by
    filter_upwards [he] with a ha
    simp [ha]
  rw [hz.fderiv_eq, fderiv_zero]
  rfl

end Corner.FibreTrial
