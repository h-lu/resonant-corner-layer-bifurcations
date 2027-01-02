module
public import Resonant.Reference.Tube
public import Resonant.Reference.Sampling
public import Resonant.Reference.Peel

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}
variable {D : Set (E N)} {H : Coeff N}
variable {P Q : E N × ℝ → Line}

def chart (T : Collar d) := region T ×ˢ {r : ℝ | |r| < T.R}
def panel (d : Data N) := d.surface ×ˢ Icc (-d.r₀) d.r₀

lemma chart_open (T : Collar d) : IsOpen (chart T) :=
  (region_open T).prod (isOpen_lt continuous_abs continuous_const)

lemma chart_star (T : Collar d) : radialStar (chart T) := by
  rintro ⟨⟨x,r⟩,t⟩ ⟨⟨hx,hr⟩,ht⟩
  refine ⟨hx,show |t*r| < T.R from ?_⟩
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hr

lemma panel_compact (hd : Geometry d) : IsCompact (panel d) :=
  hd.surface_compact.prod isCompact_Icc

lemma panel_chart (hd : Geometry d) (T : Collar d) : panel d ⊆ chart T :=
  fun _ hz => ⟨(T.near hd hz.1).self_of_nhds,(abs_le.mpr hz.2).trans_lt T.radius⟩

lemma on_panel (hy : y ∈ d.surface) (hr : |r| ≤ d.r₀) : (y,r) ∈ panel d :=
  ⟨hy,abs_le.mp hr⟩

lemma chart_point (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface) :
    (y,0) ∈ chart T := ⟨(T.near hd hy).self_of_nhds,by
      change |(0:ℝ)| < T.R; rw [abs_zero]; exact T.pos hd⟩

lemma chart_map (hd : Geometry d) (T : Collar d) : MapsTo T.X (chart T) (region T) :=
  fun _ hz => atR_mem hd (foot_mem hz.1) hz.2

lemma chart_smooth (hd : Geometry d) (T : Collar d) :
    ∀ z ∈ chart T, ContDiffAt ℝ ∞ T.X z := by
  intro z hz
  exact (atR_smooth hd (foot_mem hz.1) z.2).comp (f := fun w : E N × ℝ => (T.π w.1,w.2)) z
    ((((T.local_info _ hz.1).2.2.1).comp (f := Prod.fst) _ contDiffAt_fst).prodMk contDiffAt_snd)

def via (T : Collar d) (Y : E N → Line) := Y ∘ T.X

lemma via_sym (hd : Geometry d) (h : Symbol (region T) σ m Y) :
    Symbol (chart T) σ m (via T Y) :=
  pull_symbol h (chart_open T) (chart_smooth hd T) (chart_map hd T)

lemma via_both (hd : Geometry d) (h : Both (region T) m Y) :
    Both (chart T) m (via T Y) := fun _ hσ => via_sym hd (h _ hσ)

lemma panel_time (T : Collar d) : Both (chart T) 1 (time (E N × ℝ)) :=
  fun _ hσ => pull_symbol (A := Prod.fst) (time_bound (region_open T) hσ) (chart_open T)
    (fun _ _ => contDiffAt_fst) (fun _ hz => hz.1)

lemma peel_both (h : Both (chart T) m P) : Both (chart T) m (peel P) :=
  fun _ hσ => peel_symbol (h _ hσ) (chart_open T) (chart_star T)

lemma via_value (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface) (Y : E N → Line) (r : ℝ) :
    via T Y (y,r) = Y (d.atR y r) := by
  simp only [via,Function.comp_apply,Collar.X,(T.base hd hy).2]

end Corner.RefBuild
