module
public import Resonant.Tail.Paths

@[expose] public noncomputable section
namespace Corner.Tail
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N i n k j m : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {v : Normal} {U V : Family N} {D : Set (E N)} {Y : Set (Field N)}
  {a b c x y t ε η ξ δ ν h L q d₀ J₂ pwr γ T ρ p₀ B β : ℝ}
  {H : ℕ → ℝ} {z : Code} {r u : Controls} {A₀ : Past N}
  {F : ℕ → Controls → ℝ → ℂ → ℂ} {hh : Down p.H}

lemma pair (p : Pulses N) (d : Data N) (Ξ : ℕ → Controls → ScalarChart N)
    (a ε : ℝ) (n i : ℕ) (z : Code) (r : Controls) :
    targetMap (cut p n) d (lift Ξ n) a ε i z r =
      targetMap p d Ξ a ε (index n i) (extend n z) (pad n r) := by
  simp only [targetMap,center,kind,extend_index,lift,nu_eq,S_eq]

lemma continuous (hc : ContinuousOn
    (Function.uncurry (targetMap p d Ξ a ε (index n i))) Target.Inputs) :
    ContinuousOn (Function.uncurry (targetMap (cut p n) d (lift Ξ n) a ε i)) Target.Inputs := by
  have h := ((extend_cont n).comp (continuous_fst (Y := Controls))).prodMk
    ((pad_cont n).comp (continuous_snd (X := Code)))
  exact (hc.comp h.continuousOn (fun z (hz : z ∈ Target.Inputs) => ⟨trivial,box hz.2 n⟩)).congr
    (fun _ _ => pair ..)

def Accuracy (p : Pulses N) (d : Data N) (Ξ : ℕ → Controls → ScalarChart N)
    (a d₀ J₂ ε ξ : ℝ) (i : ℕ) :=
  ∀ z, let f := targetMap p d Ξ a ε i z
       SquareBound (fun r => (f r).1 - d₀*(r i).1) ξ ∧
       SquareBound (fun r => (f r).2 + 2*a*J₂*(r i).2 + 2*a^2*ε*center z i) ξ

lemma accuracy (h : Accuracy p d Ξ a d₀ J₂ ε ξ (index n i)) :
    Accuracy (cut p n) d (lift Ξ n) a d₀ J₂ ε ξ i := by
  intro z
  obtain ⟨h₁,h₂⟩ := h (extend n z)
  simp only [pair]
  constructor
  · simpa only [pad_index] using square h₁ n
  simpa only [pad_index,center,extend_index] using square h₂ n

lemma bounds (ht : Target.Asymptotic p d Ξ a d₀ J₂ ε)
    (hc : ∀ i, ContinuousOn (Function.uncurry (targetMap p d Ξ a ε (index n i))) Target.Inputs) :
    TargetBounds (cut p n) d (lift Ξ n) a d₀ J₂ ε := by
  refine ⟨fun i => continuous (hc i),fun ξ hξ => ?_⟩
  filter_upwards [(tends n).eventually (ht ξ hξ)] with i hi
  exact accuracy (n := n) hi

lemma solvable (h : Pulse.Solvable p d Ξ a d₀ J₂ ε ξ (index n i)) :
    Pulse.Solvable (cut p n) d (lift Ξ n) a d₀ J₂ ε ξ i := by
  rw [Pulse.Solvable,S_eq,nu_eq]
  exact ⟨h.1,h.2.1,fun _ hr => h.2.2.1 _ (box hr n),continuous h.2.2.2.1,
    accuracy (n := n) h.2.2.2.2⟩



lemma eventually_all {P : ℕ → Prop} (he : ∀ᶠ i in atTop, P i) :
    ∀ᶠ n in atTop, ∀ i, P (index n i) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 he
  exact eventually_atTop.2 ⟨n,fun m hm i => hn _ (hm.trans (Nat.le_add_right ..))⟩

theorem solve (hh : Down p.H) (ha : 0 < a) (hd : 0 < d₀) (hj : J₂ ≠ 0)
    (he : ε ∈ Ioo 0 (|J₂|/(4*a))) (ht : Target.Asymptotic p d Ξ a d₀ J₂ ε)
    (hc : ∀ᶠ i in atTop, Target.DataContinuous d (Ξ i) (p.H i^q)) :
    ∀ᶠ n in atTop, TargetBounds (cut p n) d (lift Ξ n) a d₀ J₂ ε ∧
      Interpolate (cut p n) (lift Ξ n) a ε := by
  let ξ := min (d₀/2) (|-2*a*J₂|/2)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hs : ∀ᶠ i in atTop, Pulse.Solvable p d Ξ a d₀ J₂ ε ξ i := by
    filter_upwards [ht ξ hξ,hc,Target.eventual_continuity hh he.1 hc a] with i hi hj hk
    exact ⟨(PulsePrep.positive_S hh i).ne',(Slope.positive hh i).ne',hj.nonzero,hk,hi⟩
  filter_upwards [eventually_all hs] with n hn
  exact ⟨bounds ht (fun i => (hn i).2.2.2.1),
    Pulse.interpolate ha hd hj he (min_le_left ..) (min_le_right ..)
      (fun i => solvable (n := n) (hn i))⟩


end Corner.Tail
