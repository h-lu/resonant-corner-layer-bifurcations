module
public import Resonant.Gauge.Divide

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


variable {p : ι → X × ℝ} {U : ι → Set (X × ℝ)} {B : ι → X × ℝ → Line}
    [FiniteDimensional ℝ X]

lemma tame_shrink (hb : ∃ C > 0, ∀ i, ‖p i‖ ≤ C) (t : ι → unitI) :
    Tame p (fun i z => compress (z,(t i).val)) := by
  have hi := Tame.fixed contDiff_id hb
  have hc : Tame p (fun i _ => (t i).val) := by
    refine ⟨fun _ => contDiffAt_const,fun k => ?_⟩
    by_cases h : k = 0
    · subst k
      exact ⟨1,one_pos,fun i => by
        rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (t i).property.1]
        exact (t i).property.2⟩
    exact ⟨1,one_pos,fun i => by simp [iteratedFDeriv_const_of_ne h]⟩
  exact (hi.pair hc).post (g := compress)
    (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd))

lemma peel_growth (ho : ∀ i, IsOpen (U i)) (hs : ∀ i, radialStar (U i))
    (hr : ∀ i, Reg (U i) (B i)) (hp : ∀ i, p i ∈ U i)
    (hb : ∃ C > 0, ∀ i, ‖p i‖ ≤ C)
    (hg : Growth (fun z : ι × unitI => compress (p z.1,z.2.val)) m (fun z => B z.1)) :
    Growth p m (fun i => peel (B i)) := by
  refine ⟨fun i => peel_reg (hr i) (ho i) (hs i) _ (hp i),fun k j => ?_⟩
  let J := (ι × unitI) × ℝ
  let a (z : J) := p z.1.1
  let f (z : J) (y : X × ℝ) := compress (y,z.1.2.val)
  have hf : Tame a f :=
    tame_shrink (p := a) (by obtain ⟨C,hC,h⟩ := hb; exact ⟨C,hC,fun _ => h _⟩) fun z => z.1.2
  have ht := (((hg.reindex (Prod.fst (β := ℝ))).weight k Prod.snd).eval ((0:X),(1:ℝ)))
  have hu := Weighted.comp (a := a) (F := f) ht hf
  obtain ⟨C,hC,h⟩ := hu.bound j
  refine ⟨C,hC,fun i s => segment_bound (hr i) (ho i) (hs i) (hp i) ?_⟩
  intro t ht
  exact h ((i,⟨t,ht⟩),s)


end Corner.Gauge
