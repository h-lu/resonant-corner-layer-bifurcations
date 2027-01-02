module
public import Resonant.Gauge.Algebra

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {m l : ℤ} {W H : ι → X → Line} {V : X → Line} {O K : Set X} {s t : ℝ}


open Whorl
variable {N : ℕ} {P : Pool N} {A : Profile N} {b : ι → Spot P}

lemma expressed (h : Expressed P m A) (hb : ∀ i, (b i).x ∈ band (b i).c.base.d) :
    Growth (fun i => (b i).point) m (fun i => along A (b i).c) := by
  obtain @⟨Z₀,_,_,_,O₀,F₀,V₀,ho,hp,hv,he⟩ := h
  obtain ⟨K,hk,hc,hr⟩ := hp.range
  have ha := (hp.bound hb).tame
  have hh := Growth.fixed hv hk hc (fun i => hr ⟨b i,hb i⟩)
  refine (Growth.comp (F := fun i => along F₀ (b i).c) (a := fun i => (b i).point) hh ha).congr ?_
  intro i
  filter_upwards [((continuousAt_snd : ContinuousAt Prod.snd (b i).point).eventually
    ((region_open _).eventually_mem (in_tube hb i)))] with z hz
  exact he _ hz

lemma either (h : Growth a m W) (h' : Growth a m H) {B : ι → X → Line}
    (he : ∀ i, B i =ᶠ[𝓝 (a i)] W i ∨ B i =ᶠ[𝓝 (a i)] H i) : Growth a m B := by
  refine ⟨fun i s => ?_,fun k j => ?_⟩
  · rcases he i with hi|hi
    · exact (h.smooth i s).congr_of_eventuallyEq
        (((continuousAt_fst : ContinuousAt Prod.fst (a i,s)).eventually hi).mono
          fun _ hx => congrFun hx _)
    exact (h'.smooth i s).congr_of_eventuallyEq
      (((continuousAt_fst : ContinuousAt Prod.fst (a i,s)).eventually hi).mono
        fun _ hx => congrFun hx _)
  obtain ⟨C,hC,hc⟩ := h.bound k j
  obtain ⟨D,hD,hd⟩ := h'.bound k j
  refine ⟨max C D,by positivity,fun i s => ?_⟩
  rcases he i with hi|hi
  · have ht : (fun z => rd (B i) k z s) =ᶠ[𝓝 (a i)] fun z => rd (W i) k z s :=
      hi.mono fun _ hh => congrArg (fun f => iteratedDeriv k f s) hh
    rw [(ht.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (hc i s).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (br_pos ..).le)
  have ht : (fun z => rd (B i) k z s) =ᶠ[𝓝 (a i)] fun z => rd (H i) k z s :=
    hi.mono fun _ hh => congrArg (fun f => iteratedDeriv k f s) hh
  rw [(ht.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (hd i s).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (br_pos ..).le)


end Corner.Gauge
