module
public import Resonant.Cluster.TraceWindow
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ P Q₀ : ℝ} {e₀ : ι → ℝ → Fin k → Field N} {Z₀ : ι → ℝ → ComplexAmp k → E N → ℂ}
    {Y₀ : ι → ChartData B k}

structure Controlled (β : Weight B) (U : Family N) (c : Line) (R : Regime ι)
    (τ : ι → ℝ) (S : ι → Set ℝ) (mode : Bool) (δ : ι → ℝ)
    (T : ι → ℝ → Frame B k) (D : ι → ℝ → MatrixR k)
    (d L L₀ : ℝ) (A : ι → ChartData B k) : Prop where
  setting : Setting β U c
  patch : Patch β U R τ S mode δ T D
  driven : Driven R τ (stream β U c mode R T D) δ d L
  traced : Traced β R τ δ (stream β U c mode R T D) d L A
  cover : ∀ᶠ i in R.l, Covers β (T i (τ i)) (factor c mode (R.h i) (τ i))
    (stream β U c mode R T D i (τ i)) (R.h i ^ d) (R.h i ^ L) (R.h i ^ (L+L₀))

namespace Controlled
variable (C : Controlled β U c R τ S₀ mode δ T₀ D₀ d L L₀ Y₀)
include C

lemma slices : ∀ᶠ i in R.l, let h := tick mode (R.h i) (τ i)
    ClusterSlice B.d U β.field c (R.h i) h (τ i) L L₀ (S₀ i) (Y₀ i).chart ∧
    ComplexSlice B.d U β.field c h (τ i) (R.h i ^ L) (Y₀ i).chart (Y₀ i).graphC := by
  filter_upwards [C.patch.system_near C.setting,C.traced.near,C.cover,R.pos]
    with i hsys ht hc hp
  have hv := hsys.self_of_nhds
  dsimp only at hv
  have he := C.traced.sys i
  unfold stream at he
  rw [← he] at hv
  have ha := ht.self_of_nhds.chart hv
  have hb := Real.rpow_pos_of_pos hp L
  have hh := C.traced.scale i
  unfold stream at hc
  rw [← he,← hh] at hc
  exact ⟨ha.clusterSlice hp (by linarith) hc,
    ha.complexSlice hb (by linarith) (ht.mono fun _ h => h.presented)⟩
end Controlled

def Constructed (β : Weight B) (U : Family N) (c : Line) (R : Regime ι)
    (S : ι → Set ℝ) (mode : Bool) (k : ℕ) (L L₀ P : ℝ) :=
  ∃ (δ : ι → ℝ) (T : ι → ℝ → Frame B k) (D : ι → ℝ → MatrixR k)
    (d : ℝ) (A : ι → ChartData B k), Controlled β U c (boxes R P) Prod.snd
      (S ∘ Prod.fst) mode (δ ∘ Prod.fst) (T ∘ Prod.fst) (D ∘ Prod.fst) d L L₀ (A ∘ Prod.fst)

lemma Windows.constructed (h : Windows β U R S₀ mode k) (E : Setting β U c) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ L₀ : ℝ in atTop, ∀ᶠ P : ℝ in atTop,
      Constructed β U c R S₀ mode k L L₀ P := by
  obtain ⟨δ,T,D,hp⟩ := h
  obtain ⟨p,C⟩ := hp.exists
  obtain ⟨d,hd⟩ := (C.scales E).exists
  obtain ⟨ε,hε,hr⟩ := interval B E.smooth
  filter_upwards [hd.drives,eventually_gt_atTop (0:ℝ)] with L hG hL
  filter_upwards [C.covers E hd] with L₀ hc
  filter_upwards [eventually_gt_atTop p] with P hP
  have hh := C.ready E hε hG
  obtain ⟨e,Z,hZ⟩ := trace_window (R := R) (P := p) (mode := mode)
    (P₀ := stream β U c mode R T D) (δ := δ) (d := d) (L := L) hr hP hh
  have ht := smaller_window R hP
  exact ⟨δ,T,D,d,assemble (stream β U c mode R T D) (radius R d) e Z,
    E,C.pull ht (fun _ => rfl),hG.pull ht (fun _ => rfl),⟨fun _ => rfl,fun _ => rfl,hZ⟩,
    ht.eventually (hc L hL)⟩


end Corner.Cluster
