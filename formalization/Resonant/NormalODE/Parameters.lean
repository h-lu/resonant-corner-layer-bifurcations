module
public import Resonant.NormalODE.Branches

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N i j k l : ℕ} {d : Data N} {y : E N} {g : Field N}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : X} {b : Y} {s : ℝ}
    {F : E N × X → Line} {G : X → Line}
    {O K P : Set (E N × X)} {z : E N × X} {σ t : ℝ} {m : ℤ} {π : E N → E N}
    {D : Set (E N)} {v : Normal} {κ : E N × X → ℝ}


def below (π : E N → E N) (D : Set (E N)) : Set (E N × X) := {z | π z.1 ∈ D}

structure SurfaceLift (d : Data N) (D : Set (E N)) (π : E N → E N)
    (O P : Set (E N × X)) : Prop extends Retract d π O P where
  region : Region d P
  inclusion : P ⊆ O
  trace : overSurface d O ⊆ P
  base_id : ∀ z ∈ overSurface d O, π z.1 = z.1
  split : Split P (below π D)

def Roots := ∀ {c : ℝ}, 0 < c → 0 < c^(1/3:ℝ) ∧ (c^(1/3:ℝ))^2 = c^(2/3:ℝ) ∧
  (c^(1/3:ℝ))^3 = c

def key (κ : E N × X → ℝ) (π : E N → E N) :=
  fun z => κ (foot π z) ^ (1/3:ℝ)

def linePotential (v : Normal) (D : Set (E N)) (κ : E N × X → ℝ) (z : E N × X) : Line :=
  fun s => (κ z)^(2/3:ℝ) * (if z.1 ∈ D then v.lower else v.upper) ((κ z)^(1/3:ℝ)*s)

omit [NormedSpace ℝ X] in
lemma SurfaceLift.fixed (h : SurfaceLift d D π O P) (hz : z ∈ overSurface d O) :
    foot π z = z := Prod.ext (h.base_id _ hz) rfl

omit [NormedSpace ℝ X] in
lemma SurfaceLift.value (h : SurfaceLift d D π O P) (hr : Roots) (hz : z ∈ overSurface d O)
    (hk : 0 < κ z) : branch v (below π D) (key κ π) z = linePotential v D κ z := by
  have he : z ∈ below π D ↔ z.1 ∈ D := by simp only [below,mem_ofPred,h.base_id _ hz]
  ext s
  simp only [branch,key,linePotential,scaled,h.fixed hz,(hr hk).2.1,he]

lemma SurfaceLift.positive (h : SurfaceLift d D π O P)
    (hk : ∀ z ∈ overSurface d O, ContDiffAt ℝ ∞ κ z ∧ 0 < κ z) :
    Positive P (κ ∘ foot π) :=
  ⟨fun _ hz => (hk _ (h.lands hz)).1.comp _ (h.base hz),fun _ hz => (hk _ (h.lands hz)).2⟩

lemma SurfaceLift.trace_tails (h : SurfaceLift d D π O P) {A : Series (E N × X)}
    (hf : ParamTails d P F m A) : ParamTails d O F m A := by
  have hs : overSurface d O ⊆ overSurface d P := fun _ hz => ⟨h.trace hz,hz.2⟩
  exact ⟨fun _ hz => hf.1 _ (hs hz),fun σ hσ =>
    ⟨fun k _ hz => (hf.2 σ hσ).1 k _ (hs hz),fun K hk => (hf.2 σ hσ).2 K (hk.trans hs)⟩⟩

lemma SurfaceLift.trace_rapid (h : SurfaceLift d D π O P) (hf : LocalSchwartz d P F) :
    LocalSchwartz d O F := by
  have hs : overSurface d O ⊆ overSurface d P := fun _ hz => ⟨h.trace hz,hz.2⟩
  exact ⟨fun _ hz => hf.1 _ (hs hz),fun K hk => hf.2 K (hk.trans hs)⟩


variable [FiniteDimensional ℝ X]

lemma SurfaceLift.solve (h : SurfaceLift d D π O P) (hr : Roots) (hv : Calibrated v)
    (hk : ∀ z ∈ overSurface d O, ContDiffAt ℝ ∞ κ z ∧ 0 < κ z) :
    ParamInverse v d D O κ := by
  have hq := h.positive hk
  have hp : Positive P (key κ π) := ⟨fun _ hz =>
    (hq.1 _ hz).rpow_const_of_ne (hq.2 _ hz).ne',fun _ hz => (hr (hq.2 _ hz)).1⟩
  have he (z) (hz : z ∈ overSurface d O) := h.value (v := v) hr hz (hk z hz).2
  refine ⟨?_,?_,?_⟩
  · intro F m A hf
    obtain ⟨U,B,hu,hb,hs,hsol⟩ := h.split.polynomial hv hp hq
      (fun _ hz => (hr (hq.2 _ hz)).2.2) (h.expansion hf)
    refine ⟨U,B,h.trace_tails (h.region.param_tails hu),fun hF =>
      h.trace_rapid (h.region.local_schwartz (hs (h.schwartz hF))),?_⟩
    intro z hz
    have ht := hsol z (h.trace hz)
    rw [he z hz,Function.comp_apply,h.fixed hz] at ht
    refine ⟨ht.1,ht.2,fun σ hσ k => ?_⟩
    simpa only [footSeries,Function.comp_apply,h.fixed hz] using hb σ hσ k z (h.trace hz)
  · intro τ hτ K hK _ hreg F hf
    have ht : SmoothOn P (τ ∘ foot π) := fun _ hz =>
      (hτ _ (h.lands hz)).comp _ (h.base hz)
    let W := allowed v P (below π D) (key κ π) (τ ∘ foot π)
    have hw : Region d W :=
      ⟨(h.split.allowed_split hv hp ht).op,fun _ hz => h.region.normal _ hz.1⟩
    obtain ⟨U,hu,hsol⟩ := h.split.direct hv hp ht (h.schwartz hf)
    refine ⟨W,fun _ hz => h.inclusion hz.1,hw.op,?_,U,hw.local_schwartz hu,?_⟩
    · intro z hz
      refine ⟨⟨h.trace (hK hz),?_⟩,(hK hz).2⟩
      rw [he z (hK hz),Function.comp_apply,h.fixed (hK hz)]
      exact hreg z hz
    intro z hz
    have hz' : z ∈ overSurface d O := ⟨h.inclusion hz.1.1,hz.2⟩
    have hZ := hsol z hz.1
    simp only [he z hz',Function.comp_apply,h.fixed hz'] at hZ
    exact hZ
  intro F hf horth
  let q := fun z => κ (foot π z) ^ (1/6:ℝ)
  have hc : ∀ z ∈ P, 0 < q z := fun _ hz => Real.rpow_pos_of_pos (hq.2 _ hz) _
  obtain ⟨U,hu,hsol⟩ := h.split.ground hv hp hc (h.schwartz hf)
    (fun _ hz hD => horth _ (h.lands hz) hD)
  refine ⟨U,h.trace_rapid (h.region.local_schwartz hu),fun z hz hD => ?_⟩
  have hz' : z ∈ below π D := by
    change π z.1 ∈ D
    rwa [h.base_id z hz]
  have hs := hsol z (h.trace hz) hz'
  rw [he z hz] at hs
  simp only [q,key,Function.comp_apply,h.fixed hz,(hr (hk z hz).2).2.1] at hs
  exact hs

end Corner.NormalODE
