module
public import Resonant.JetEnergy.Expansion

@[expose] public noncomputable section
namespace Corner.JetEnergy
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy

open Mixed
variable {F : ι → ℝ → Frame B k} {D' : ι → ℝ → MatrixR k} {d P : ℝ}
    {mode : Bool}

lemma pull {κ : Type} {R' : Regime κ} {π : κ → ι}
    (C : Controlled β U c R τ S₀ mode δ F D' d L L₀ A₁)
    (ht : Tendsto π R'.l R.l) (he : ∀ i, R'.h i = R.h (π i)) :
    Controlled β U c R' (τ ∘ π) (S₀ ∘ π) mode (δ ∘ π) (F ∘ π) (D' ∘ π) d L L₀ (A₁ ∘ π) := by
  refine ⟨C.setting,C.patch.pull ht he,?_,?_,?_⟩
  · unfold stream
    simpa only [stream,Function.comp_def,he] using C.driven.pull ht he
  · unfold stream
    simpa only [stream,Function.comp_def,he] using C.traced.pull ht he
  · filter_upwards [ht.eventually C.cover] with i hi
    simp only [Function.comp_apply,stream,he] at hi ⊢
    exact hi

lemma center (R : Regime ι) (P : ℝ) :
    Tendsto (fun i => (i,(0:ℝ))) R.l (RankOne.boxes R P).l := by
  apply tendsto_def.mpr
  intro s hs
  have he : ∀ᶠ i in (RankOne.boxes R P).l, i ∈ s := hs
  filter_upwards [RankOne.boxes_iff.mp he,R.pos] with i hi hp
  exact hi _ (by rw [abs_zero]; positivity)

lemma family (C : Controlled β U c R (fun _ => 0) S₀ false δ F D' d L L₀ A₁) :
    FamilyBounds R β U c S₀ A₁ := by
  have he := C.traced.sys
  have ha := C.driven.paths
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [C.patch.system_near C.setting,C.traced.near,R.pos] with i hsys ht hp
    have hv := hsys.self_of_nhds
    dsimp only at hv
    have hn := he i
    unfold stream at hn
    rw [← hn] at hv
    exact ⟨_,_,_,_,_,_,_,by positivity,ht.self_of_nhds.chart hv⟩
  · simp_rw [he,C.traced.scale,Cluster.System.wR]
    have h₀ := ((C.driven.wave_zero 0).clm (field B).re).val
    simpa only [← amp_up,map_zero] using h₀
  · simp_rw [he]
    exact (ha.frame 0).val
  · simp_rw [he]
    exact (ha.inv 0).val
  · simp_rw [he]
    exact (ha.error 0).val
  · obtain ⟨_,_,hs,hc,_⟩ := C.setting.weight
    exact (log_path hc (hs.mono fun _ h => h.2) false C.patch.time 0).val

end Corner.JetEnergy
