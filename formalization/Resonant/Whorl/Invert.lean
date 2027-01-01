module
public import Resonant.Whorl.Differentiate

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


variable {V : Line}

def head (N : ℕ) (V : Line) : Profile N := fun a => potential V (scale a)

lemma cube_pos {p : X → ℝ} (h : Positive O p) : Positive O (fun x => p x ^ 3) :=
  ⟨fun _ hx => (h.1 _ hx).pow _,fun _ hx => pow_pos (h.2 _ hx) _⟩

lemma head_expr (P : Pool N) (hv : Calibrated v) (hV : Matched V) :
    Expressed P 1 (head N V) := by
  have hp : Positive (Ioi (0:ℝ)) id := ⟨fun _ _ => contDiffAt_id,fun _ hx => hx⟩
  have hq := cube_pos hp
  have he := hp.ends (q := fun x => id x ^ 3) isOpen_Ioi hV.smooth
    (hv.laws.2.2.2.1 _ hV).2.2.2 (fun _ _ => rfl)
  exact ⟨isOpen_Ioi,Parameter.scale_pos P,he.symbol hq isOpen_Ioi,fun _ _ _ => rfl⟩

lemma solve_param [FiniteDimensional ℝ X] {J : X → Line}
    (ho : IsOpen O) (hp : Parameter P O F) (hJ : Both O m J)
    (he : ∀ a, EqOn (W a) (J ∘ F a) (region a.tube))
    (hV : Matched V) (hn : RegularShift V 0) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    ∃ H, Expressed P (m-1) H ∧ ∀ a, EqOn (act (head N V a) (H a)) (W a) (region a.tube) := by
  have hr := ho.prod (isOpen_Ioi (a := (0:ℝ)))
  have h : Positive (O ×ˢ Ioi (0:ℝ)) Prod.snd :=
    ⟨fun _ _ => contDiffAt_snd,fun _ hx => hx.2⟩
  have h' : Both (O ×ˢ Ioi (0:ℝ)) m (J ∘ Prod.fst) :=
    fun _ hσ => pull_symbol (A := Prod.fst) (hJ _ hσ) hr (fun _ _ => contDiffAt_fst)
      (fun _ hz => hz.1)
  obtain ⟨Y,hy,heq⟩ := solve_bounded hV hn hr h (cube_pos h) (fun _ _ => rfl) h' hm hm'
  refine ⟨fun a x => Y (F a x,scale a x),
    ⟨hr,hp.prod (Parameter.scale_pos P),hy,fun _ _ _ => rfl⟩,fun a x hx => ?_⟩
  exact (heq (F a x,scale a x) ⟨hp.maps a hx,(RefBuild.scale_pos a.valid _).2 x hx⟩).trans (he a hx).symm

lemma Expressed.solve (h : Expressed P m W) (hV : Matched V) (hn : RegularShift V 0)
    (hm : 0 ≤ m) (hm' : m ≤ 1) :
    ∃ H, Expressed P (m-1) H ∧ ∀ a, EqOn (act (head N V a) (H a)) (W a) (region a.tube) := by
  obtain ⟨ho,hp,hJ,he⟩ := h
  exact solve_param ho hp hJ he hV hn hm hm'


end Corner.Whorl
