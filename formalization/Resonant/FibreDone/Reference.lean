module
public import Resonant.FibreDone.Classical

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


lemma residual_cost (H : Prepared G U R)
    (hp : FlatOnSet R (fun _ => B.d.closed) (residual B.d U ∘ R.h)) (β : Weight B) :
    Cost R true (residualIn R B β U) := by
  have hc : Cost R true (fun i => RankOne.err B U (R.h i)) := by
    intro K
    filter_upwards [H.regular,hp K,R.pos] with i hi he hh
    rw [ContinuousMap.norm_le _ (Real.rpow_nonneg hh.le K)]
    intro x
    rw [← RankOne.res_real hi x,Real.norm_eq_abs]
    exact he x x.2
  exact hc.mul_left (Cost.const R β.square)

lemma residual_fixed (hd : Geometry δ) (hp : HalfSpace δ) (h : ℝ)
    (Y : Family (k+1+j)) :
    Rotary.Fixed δ j r (residual (rotated δ j r) (sectionRef k j Y) h) := by
  intro x _ y _ he
  obtain ⟨g,hg,rfl⟩ := Rotary.transitive he
  have ha := action hd hp ∅ r hg
  have ht : pull (sectionRef k j Y) g = sectionRef k j Y := by
    funext s z
    simp only [pull,sectionRef,retract,sectionMap,Function.comp_apply,hg z]
  have hh := ha.res (U := sectionRef k j Y) h x
  rwa [ht] at hh

lemma belongs (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (H : Prepared (rotations ha) (sectionRef k j Y) R) (β : Weight A) :
    ∀ᶠ i in R.l, residualIn R (domain ha) (weightUp hp ha β) (sectionRef k j Y) i ∈
      (rotations ha).fixed := by
  filter_upwards [H.regular] with i hi
  exact (rotations ha).mul ((rotations ha).sq (weight_fixed hp ha β.smooth β.pos))
    ((fixed_iff (RankOne.res_real hi)).2 (residual_fixed A.ok hp _ _))

lemma recover (ha : Geometry (rotated δ j r))
    (H : Prepared (rotations ha) (sectionRef k j Y) R)
    (he : Corrected R (rotations ha) (sectionRef k j Y))
    (hs : FlatOnSet R (fun _ => (rotated δ j r).closed)
      (fun i => Y (R.h i) - sectionRef k j Y (R.h i))) (K : ℝ) :
    ∀ᶠ i in R.l, Rotary.At δ j r Y (R.h i) K := by
  filter_upwards [exact_field H he (K+1),hs (K+1),RankOne.shrink_bound R (lt_add_one K) 2 zero_lt_one]
    with i ⟨f,hf,h₁,u,hu,he'⟩ h₂ hc
  refine ⟨f,hf,?_,(fixed_iff he').mp hu⟩
  intro x hx
  have h₃ := h₁ x hx
  have h₄ := h₂ x hx
  simp only [Pi.sub_apply] at h₃ h₄ ⊢
  rw [abs_sub_comm] at h₄
  exact (abs_sub_le _ _ _).trans ((add_le_add h₃ h₄).trans (by linarith))

end Corner.FibreDone
