module
public import Resonant.Whorl.Amplitude

@[expose] public noncomputable section
namespace Corner.Whorl
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore NormalODE Sample
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k l : ℕ} {m n : ℤ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Pool N} {a b : Site N} {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {O : Set X} {U : Set Y} {W H : Profile N} {v : Normal}


abbrev Strip (P : Pool N) := {a : Spot P // a.x ∈ band a.c.base.d}

def atSpot (F : Slow N X) (p : Strip P) := F p.val.site p.val.x

structure Parameter (P : Pool N) (O : Set X) (F : Slow N X) : Prop extends Amplitude P F where
  maps : ∀ a, MapsTo (F a) (region a.tube) O
  range : ∃ K ⊆ O, IsCompact K ∧ ∀ p : Strip P, atSpot F p ∈ K

namespace Parameter
lemma free [FiniteDimensional ℝ X] (h : Amplitude P F) : Parameter P univ F := by
  have hb : Seen (fun p : Strip P => p.val) F := h.bound fun p => p.property
  obtain ⟨C,_,hC⟩ := hb.value
  refine ⟨h,fun _ _ _ => mem_univ _,closedBall 0 C,subset_univ _,
    isCompact_closedBall _ _,fun p => ?_⟩
  rw [mem_closedBall,dist_zero_right]
  exact hC p

lemma prod (h : Parameter P O F) (h' : Parameter P U G) :
    Parameter P (O ×ˢ U) (fun a x => (F a x,G a x)) := by
  obtain ⟨K,hk,hc,hr⟩ := h.range
  obtain ⟨L,hl,hd,hs⟩ := h'.range
  exact ⟨h.toAmplitude.pair h'.toAmplitude,fun a _ hx => ⟨h.maps a hx,h'.maps a hx⟩,
    K ×ˢ L,prod_mono hk hl,hc.prod hd,fun p => ⟨hr p,hs p⟩⟩

lemma scale_pos (P : Pool N) : Parameter P (Ioi 0) scale := by
  obtain ⟨K,hc,hk,h⟩ := scale_range (P := P) (b := fun p : Strip P => p.val) fun p => p.property
  exact ⟨amplitude_scale P,fun a x hx => (RefBuild.scale_pos a.valid _).2 x hx,
    K,hk,hc,h⟩
end Parameter

/-- Each profile depends on a finite-dimensional parameter. Its range over
the entire family stays in a compact subset of the parameter domain. -/
inductive Expressed (P : Pool N) (m : ℤ) (W : Profile N) : Prop
  | intro {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {O : Set X} {F : Slow N X} {V : X → Line}
      (ho : IsOpen O) (hp : Parameter P O F) (hv : Both O m V)
      (he : ∀ a, EqOn (W a) (V ∘ F a) (region a.tube))

namespace Expressed
lemma both (h : Expressed P m W) (a : Site N) : Both (region a.tube) m (W a) := by
  obtain ⟨ho,hp,hv,he⟩ := h
  exact fun _ hσ => (pull_symbol (hv _ hσ) (region_open _)
    (hp.smooth a) (hp.maps a)).congr (region_open _) (he a)

lemma congr (h : Expressed P m W) (eq : ∀ a, EqOn (H a) (W a) (region a.tube)) :
    Expressed P m H := by
  obtain ⟨ho,hp,hv,he⟩ := h
  exact ⟨ho,hp,hv,fun a => (eq a).trans (he a)⟩

lemma mono (h : Expressed P m W) (hm : m ≤ n) : Expressed P n W := by
  obtain ⟨ho,hp,hv,he⟩ := h
  exact ⟨ho,hp,hv.mono hm,he⟩

lemma line (h : Expressed P m W) (j : ℕ) :
    Expressed P (m-j) (fun a => rd (W a) j) := by
  obtain ⟨ho,hp,hv,he⟩ := h
  exact ⟨ho,hp,hv.line j,fun a _ hx => congrArg (iteratedDeriv j) (he a hx)⟩

lemma both_id : Both (univ : Set ℝ) 0 (coeff id) := by
  intro σ _ j
  cases j with
  | zero => rw [rd_zero]; exact coefficient fun _ _ => contDiffAt_id
  | succ j =>
    rw [show rd (coeff (id : ℝ → ℝ)) (j+1) = 0 by
      ext x t
      rw [rd,iteratedDeriv_succ',show deriv (coeff id x) = 0 from funext fun _ => deriv_const _ _]
      simp]
    exact NormalODE.zero _ _ _

lemma fixed (h : Amplitude P A) : Expressed P 0 (fun a => coeff (A a)) :=
  ⟨isOpen_univ,Parameter.free h,both_id,
    fun _ _ _ => rfl⟩

lemma zero (P : Pool N) (m : ℤ) : Expressed P m 0 :=
  ⟨isOpen_univ,Parameter.free (Amplitude.const P (0:ℝ)),
    fun _ _ => NormalODE.Symbol.zero _ _ _,fun _ _ _ => rfl⟩

end Expressed


end Corner.Whorl
