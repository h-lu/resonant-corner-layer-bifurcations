module
public import Resonant.RingGap.Test

@[expose] public noncomputable section
namespace Corner.PulseLine
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}

def base (V : Family N) (W₀ : Past N) (i : ℕ) (r : Controls) := V + W₀ i r

lemma off (hs : History v B.d D V p A₀ W₀) (hl : Label B.d D)
    (h : s ∈ Icc (p.H i/2) (2*p.H i)) (hx : x ∈ coreTube B.d D s)
    (u : Controls) (b : ℝ) : W₀ i u b x = 0 := by
  obtain ⟨a,ha,c,_,ho⟩ := (hs i).off
  obtain ⟨y,hy,t,ht,rfl⟩ := hx
  have h₀ : RefBuild.surfDist B.d (B.d.atR y t) < a := by
    have h₁ := Metric.infDist_le_dist_of_mem (x := B.d.atR y t) (hl.1 hy)
    rw [Outside.tube_distance B.ok (hl.1 hy)] at h₁
    exact (h₁.trans ((abs_le.mpr ht).trans (Real.sqrt_le_sqrt h.2))).trans_lt ha
  exact (ho _ (fun hx => h₀.not_ge hx.1) u b).eq_of_nhds

lemma at_base (hs : History v B.d D V p A₀ W₀) (ht : Terms p)
    (hb : s ∈ Icc (p.H i/2) (2*p.H i)) (hv : At B V s) (r : Controls) :
    At B (base V W₀ i r) s := by
  have he : A₀ i r =ᶠ[𝓝 s] base V W₀ i r + RefBuild.fixed (prior p r i) := by
    rw [base,add_right_comm,add_assoc]
    exact (hs i).near r _ hb
  have hu := regular_congr he (((hs i).small s hb).1 r)
  have hreg (x : E N) (hx : x ∈ B.d.closed) :
      ContDiffAt ℝ ∞ (Function.uncurry (base V W₀ i r)) (s,x) := by
    have h₁ : ContDiffAt ℝ ∞ (Function.uncurry (RefBuild.fixed (prior p r i))) (s,x) :=
      (ht.partial_reg r i).contDiffAt.comp _ contDiffAt_snd
    have h₂ := (hu.2 _ hx).sub h₁
    exact h₂.congr_of_eventuallyEq (Eventually.of_forall fun z => by
      simp only [Function.uncurry_def,Pi.add_apply,
        add_sub_cancel_right])
  obtain ⟨a,_,b,hb,ho⟩ := (hs i).off
  have hn := ho.neumann (ann_interior B.ok hb a) B.ok r s
  have hw : ClassicalField B.d (W₀ i r s) := by
    refine ⟨fun x hx => ?_,hn⟩
    have hh := ((joint_slice (hreg x hx)).of_le (m := 2) (by simp)).sub (hv.field.1 _ hx)
    simpa only [base,Pi.add_apply,add_sub_cancel_left] using hh
  exact ⟨hv.pos,plus_field hv.field hw,hreg⟩



lemma size (hs : History v d D V p A₀ W₀)
    (hb : s ∈ Icc (p.H i/2) (2*p.H i)) :
    SquareJet d (fun r => W₀ i r s) 0 (p.H i^2) := by
  simpa only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] using
    (hs i).size _ hb 0 (Nat.zero_le i) 0 (Nat.zero_le i)

lemma center_mem (h : 0 < s) : s ∈ Icc (s/2) (2*s) := ⟨by linarith,by linarith⟩

lemma remote (hs : History v B.d D V p A₀ W₀) (ht : Terms p) (hl : Label B.d D)
    (hv : At B V (p.H i)) (hu : Box r₀) :
    Remote B.d D (p.H i) (V (p.H i)) (base V W₀ i r₀ (p.H i)) := by
  have hb := center_mem hv.pos
  refine ⟨(at_base hs ht hb hv r₀).field,?_,fun x hx => ?_⟩
  · rw [base,Pi.add_apply,add_sub_cancel_left]
    simpa only [SupLE,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (size hs hb r₀ hu).2.1
  · rw [base,Pi.add_apply,Pi.add_apply,off hs hl hb hx,add_zero]

lemma test (hs : History v B.d D V p A₀ W₀) (hl : Label B.d D)
    (hh : 0 < p.H i) (hu : Box r₀) (hw : Box r₁) :
    ∃ g : Field N, FieldVariation B.d B.d.closed
      (fun s => W₀ i (Corner.move r₀ r₁ s) (p.H i)) g ∧
      Test B D (p.H i) (sample B g) := by
  have hb := center_mem hh
  obtain ⟨g,hg,hb'⟩ := (size hs hb r₀ hu).2.2 r₁ hw
  have he := read_sample B (show ContinuousOn g B.d.closed from
    fun _ hx => (hg.1 _ hx).continuousAt.continuousWithinAt)
  refine ⟨g,hg,(ContinuousMap.norm_le _ (sq_nonneg _)).mpr (fun x => ?_),fun x hx => ?_⟩
  · rw [← he x]
    simpa only [norm_iteratedFDeriv_zero] using hb' x x.2
  rw [← he x]
  have hv := hg.2.1.1 x x.2
  simp only [off hs hl hb hx] at hv
  exact hv.unique (hasDerivAt_const _ _)


end Corner.PulseLine
