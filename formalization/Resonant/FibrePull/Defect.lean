module
public import Resonant.FibrePull.Potential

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

open LogMask (Localized)
variable {G₀ : ι → Field N}

lemma defect_flat
    (hc : Cost (onSet R B.d.Ω) false (Locality.eval (fun i => LogTail.shifted β U (R.h i) (ℓ i))))
    (h₀ : ∀ᶠ i in R.l, ∀ x ∈ B.d.Ω, LogMask.defect β U (R.h i) (ℓ i) (G₀ i) x = 0)
    (hp : ∀ᶠ i in R.l, Smooth B.d.closed (G₀ i))
    (hs : ∀ᶠ i in R.l, Smooth B.d.closed (F i))
    (ha : ∀ n, Spatial R true B.d n (fun i => F i - G₀ i)) :
    FlatOnSet R (fun _ => B.d.Ω) (fun i => LogMask.defect β U (R.h i) (ℓ i) (F i)) := by
  have hh : FlatOnSet R (fun _ => B.d.Ω) (fun i => F i - G₀ i) := by
    intro K
    filter_upwards [(ha 0).flat K] with i hi x hx
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hi x (subset_closure hx)
  have he := (flat_iff.mp hh).mul_left hc
  have ht := (LogMask.laplacian (ha 2)).mul_left (Cost.pow (onSet R B.d.Ω) 2)
  apply flat_iff.mpr
  apply (he.sub ht).congr
  apply on_iff.mpr
  filter_upwards [h₀,hp,hs] with i hi hg hf x hx
  have hx' := subset_closure hx
  have he := hi x hx
  have hl : Lap (F i - G₀ i) x = Lap (F i) x - Lap (G₀ i) x :=
    ((hf _ hx').of_le (by simp : (2:ℕ∞ω) ≤ ∞)).laplacian_sub ((hg _ hx').of_le (by simp))
  simp only [Locality.eval,Function.comp_apply,LogMask.defect,Pi.sub_apply,hl] at he ⊢
  rw [show (onSet R B.d.Ω).h (i,x) = R.h i from rfl]
  linear_combination he

lemma cutoff
    (hD : Label B.d D) (hb : 0 < b)
    (hc : Cost (onSet R B.d.Ω) false (Locality.eval (fun i => LogTail.shifted β U (R.h i) (ℓ i))))
    (h₀ : ∀ᶠ i in R.l, ∀ x ∈ B.d.Ω, LogMask.defect β U (R.h i) (ℓ i) (F i) x = 0)
    (hs : ∀ᶠ i in R.l, Smooth B.d.closed (F i))
    (hj : ∀ n, Away.Jets R false n (fun i => Away.trace B (F i)))
    (ht : FlatOnSet R (fun i => LogTail.exterior B.d D (b/4) (R.h i)) F) :
    ∃ Y, Localized R β U D b ℓ F Y := by
  obtain ⟨χ,hχ⟩ := LogMask.mask R hD hb
  have hr := hs.mono fun i hi => Away.trace_eq B hi
  have hp := hχ.flat hs hr hj ht
  have hS : ∀ᶠ i in R.l, Smooth B.d.closed (χ i * F i) :=
    hs.mono fun i hi x hx => (hχ.smooth i x hx).mul (hi _ hx)
  refine ⟨_,hχ.regular hD hs,fun n => ?_,?_,defect_flat hc h₀ hs hS hp⟩
  · apply ((hχ.jets n).mul (hj n)).spatial hS
    filter_upwards [hr] with i hi x
    rw [ContinuousMap.mul_apply,Pi.mul_apply,Away.trace_eq B (hχ.smooth i) x,hi]
  intro K
  filter_upwards [(hp 0).flat K] with i hi x hx
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hi x hx

end Corner.FibrePull
