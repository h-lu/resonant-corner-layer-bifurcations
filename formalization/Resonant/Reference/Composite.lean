module
public import Resonant.Reference.PhysicalSmooth

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y e : E N} {r h s t σ a b : ℝ} {i j k l n : ℕ}
variable {m : Mode} {F G : TraceFn N} {w u : ℝ → Line} {o : Letter N} {z : Coord N}
open NormalODE Outside Physical
variable {T : Collar d} {v : Normal} {W : Coeff N} {D : Set (E N)}
    {f g : Family N} {χ : Line} {P Q : E N × ℝ → Line} {p q : ℤ} {c : ℝ}

lemma Preliminary.side (hf : Preliminary d T W f) (hd : Geometry d) (hv : Calibrated v)
    (hD : Label d D) (hw : Tube v d D T W) (hc : Cut χ d.r₀)
    (hσ : Side σ) (i j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r, valid d (.trace σ) h r → ∀ y ∈ d.surface,
      covNorm d (sectionAt (logAt i (actualTrace v d D f χ)) h r) j y ≤
        C * |physicalRate h r| := by
  refine (hf.traceDiff hd hw hc hσ (j+i)).composite hd
    (trace_reg hd hv hD hf.smooth χ σ) ?_
  filter_upwards [small] with h hh y hy r hr
  filter_upwards [lt_mem_nhds hh.1] with a ha
  exact hw.trace_eq hd hD hc hσ (Nat.le_add_right 1 _) f hy hr.1 hr.2 ha

lemma Preliminary.inner_trace (hf : Preliminary d T W f) (hd : Geometry d) (hv : Calibrated v)
    (hD : Label d D) (hw : Tube v d D T W) (hc : Cut χ d.r₀) (i j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ →
      covNorm d (fun z => logD i (fun a =>
        traceError d (f a) r z - innerTerm v d D χ a z r) h) j y ≤
          C*h^3/(h+|d.q (d.atR y r)|) := by
  obtain ⟨A,hA,ha⟩ := rate_q hd T
  obtain ⟨B,hB,hb⟩ := hf.side hd hv hD hw hc (σ := -1) (Or.inl rfl) i j
  obtain ⟨C,hC,hc'⟩ := hf.side hd hv hD hw hc (σ := 1) (Or.inr rfl) i j
  refine ⟨max B C*A,mul_pos (lt_max_of_lt_left hB) hA,?_⟩
  filter_upwards [hb,hc',small] with h hb hc' hh y hy r hr
  have he : covNorm d (sectionAt (logAt i (actualTrace v d D f χ)) h r) j y ≤
      max B C * |physicalRate h r| := by
    rcases le_total r 0 with hs|hs
    · exact (hb _ ⟨hr.le,show 0 ≤ -1*r by simpa⟩ _ hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact (hc' _ ⟨hr.le,show 0 ≤ 1*r by simpa⟩ _ hy).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  refine he.trans ((mul_le_mul_of_nonneg_left (ha h hh.1 y hy _ hr.le)
    (le_max_of_le_left hB.le)).trans_eq ?_)
  rw [← mul_div_assoc,← mul_assoc]

lemma Preliminary.composite (hf : Preliminary d T W f) (hd : Geometry d) (hv : Calibrated v)
    (hD : Label d D) (hw : Tube v d D T W) :
    ∃ χ χb b, Composite v d D f χ χb b := by
  obtain ⟨χ,hχ⟩ := cut_exists hd.tube.1
  obtain ⟨χb,b,hb,ht,hA,hB⟩ := hf.boundary
  exact ⟨χ,χb,b,hχ,hb,ht,hf.inner_trace hd hv hD hw hχ,hA,hB⟩

end Corner.RefBuild
