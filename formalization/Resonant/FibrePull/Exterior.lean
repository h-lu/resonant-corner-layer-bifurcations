module
public import Resonant.FibrePull.Field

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

lemma project (hd : Geometry δ) (hp : HalfSpace δ) (hD : Label δ Γ)
    (hb : b < δ.r₀) (hx : x₁ ∈ strip (rotated δ j r) (quotient (k+1) j ⁻¹' Γ) b) :
    quotient (k+1) j x₁ ∈ strip δ Γ b := by
  obtain ⟨y,hy,t,ht,rfl⟩ := hx
  have hy' : quotient (k+1) j y ∈ Γ := hy
  have hm := hp _ (hD.1 hy').1
  have he := Rotation.atR hd hp (Rotation.dir_norm hm) (hD.1 hy').1 r t
  rw [Rotation.recover hm] at he
  have ht' : δ.atR (quotient (k+1) j y) t ∈ strip δ Γ b :=
    ⟨_,hy',_,ht,rfl⟩
  have hu := hp _ (subset_closure (strip_domain hd hD hb ht'))
  rw [he,section_eq (Rotation.dir_norm hm) hu.le]
  exact ht'

lemma exterior (hd : Geometry δ) (hp : HalfSpace δ) (hD : Label δ Γ)
    (he : FlatOnSet R (fun i => LogTail.exterior (rotated δ j r) (quotient (k+1) j ⁻¹' Γ) b
      (R.h i)) T) :
    FlatOnSet R (fun i => LogTail.exterior δ Γ b (R.h i)) (fun i => down k j (T i)) := by
  have hc : ContinuousOn (fun a : E (k+1) => (gain j a)⁻¹) δ.closed :=
    fun _ hx => ((gain_smooth j (hp _ hx)).continuousAt.inv₀
      (FibreGauge.pos j (hp _ hx)).ne').continuousWithinAt
  obtain ⟨C,hC⟩ := hd.compact.exists_bound_of_continuousOn hc
  intro K
  filter_upwards [he (K+1),RankOne.shrink_bound R (lt_add_one K) C zero_lt_one,
    ((LogTail.shrink b).comp R.down).eventually (gt_mem_nhds hd.tube.1),R.pos]
      with i hi ht hr hh a hx
  have ha := enters hp hx.1 j r
  have hm : ray (Rotation.pole j) a ∉ strip (rotated δ j r) (quotient (k+1) j ⁻¹' Γ)
      (b * R.h i * Rlog (R.h i)) := by
    intro h
    have hf := project hd hp hD hr h
    rw [section_eq (Rotation.pole_norm j) (hp _ hx.1).le] at hf
    exact hx.2 hf
  rw [_root_.one_mul] at ht
  rw [down,abs_mul,← Real.norm_eq_abs ((gain j a)⁻¹)]
  exact (mul_le_mul (hC a hx.1) (hi _ ⟨ha,hm⟩) (abs_nonneg _)
    ((norm_nonneg _).trans (hC _ hx.1))).trans ht.le

lemma jets (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (hs : ∀ᶠ i in R.l, Smooth (rotated A.d j r).closed (T i))
    (hg : ∀ n, Spatial R false (rotated A.d j r) n T) (n : ℕ) :
    Away.Jets R false n (fun i => Away.trace A (down k j (T i))) := by
  let q := ray (k := k) (Rotation.pole j)
  let f := fun a : E (k+1) => (gain j a)⁻¹
  have hf : Smooth A.d.closed f :=
    fun _ h => (gain_smooth j (hp _ h)).inv (FibreGauge.pos j (hp _ h)).ne'
  have hr : MapsTo q A.d.closed (rotated A.d j r).closed := fun _ hx => enters hp hx _ _
  have hc : ∀ᶠ i in R.l, Smooth A.d.closed (T i ∘ q) :=
    hs.mono fun _ h x hx => (h _ (hr hx)).comp x q.contDiff.contDiffAt
  have he := hc.mono fun _ hi => Away.trace_eq A hi
  have hq := Away.Jets.of_spatial hc he (poly ha A.ok hs hg (fun _ _ => q.contDiff.contDiffAt) hr) n
  apply ((Away.Jets.smooth (B := A) R n hf).mul hq).congr
  filter_upwards [hs,he] with i hi ht
  ext x
  rw [ContinuousMap.mul_apply,← ht,← Away.trace_eq A (smooth hp hi)]
  rfl

end Corner.FibrePull
