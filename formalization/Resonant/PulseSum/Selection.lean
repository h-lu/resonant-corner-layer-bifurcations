module
public import Resonant.PulseSum.Threshold

@[expose] public noncomputable section
namespace Corner.PulseSum
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
variable {F G : ℕ → Batch ι N} {θ : Line} {m : ℕ} {δ : ℕ → ℝ}

def term (θ : Line) (a : ℝ) (f : Batch ι N) := PulseBatch.lift (taper θ a) * f

def fits (K : Set (E N)) (ρ : Field N) (n : ℕ) (f : Batch ι N) :=
  ∀ h > 0, ∀ m ≤ n, ∀ x ∈ K, Jet {x} h n (weightN n * h^n * |ρ x|^m) f

lemma off (ht : Cut θ 1) (ha : 0 < a) (hl : a < h) (f : Batch ι N) :
    PulseBatch.Same K h 0 (term θ a f) := by
  intro e t x _
  have hc : ContinuousAt (fun z : Point N => z.1.2) ((t,h),x) := continuousAt_fst.snd
  filter_upwards [hc.eventually (lt_mem_nhds hl)] with z hz
  have hh' : 1 ≤ |z.1.2 / a| :=
    ((one_le_div ha).mpr (le_of_lt hz)).trans (le_abs_self _)
  simp [view,term,PulseBatch.lift,taper,cut_off ht hh']

lemma select_one (ht : Cut θ 1) (hf : Fast K ρ ((n:ℝ)+3) f) :
    ∃ a ∈ Ioo (0:ℝ) (1/(n+1:ℝ)), fits K ρ n (term θ a f) := by
  obtain ⟨C,hC,hj⟩ := taper_bound K ht.2.1 n
  have hw := weightN_pos n
  have hp : 0 < weightN n / (2^n*C) := by positivity
  have hu := all_thresholds hf (b := n) (by linarith) hp n
  obtain ⟨r,hr,hb⟩ := (nhdsGT_basis 0).mem_iff.mp hu
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hr
    (show (0:ℝ) < 1/(n+1:ℝ) by positivity))
  refine ⟨a,⟨ha,(lt_min_iff.mp ha').2⟩,fun h hh m hm x hx => ?_⟩
  rcases lt_or_ge a h with hl|hl
  · exact ((zero_jet {x} h n).mono (by positivity : 0 ≤ weightN n * h^n * |ρ x|^m)).congr
      (off ht ha hl _)
  have hg := hb (show h ∈ Ioo 0 r from ⟨hh,hl.trans_lt (lt_min_iff.mp ha').1⟩) m hm x hx
  have he := (of_jet (hj a h hh hl) hC.le hx).mul hg hC.le (by positivity)
  rw [Real.rpow_natCast,← mul_assoc,← mul_assoc,mul_div_cancel₀ _
    (by positivity : (2:ℝ)^n*C ≠ 0)] at he
  exact he

def terms (θ : Line) (δ : ℕ → ℝ) (F : ℕ → Batch ι N) (n : ℕ) :=
  term θ (δ n) (F (n+1) - F n)

structure Choice (K : Set (E N)) (ρ : Field N) (F : ℕ → Batch ι N) (θ : Line)
    (δ : ℕ → ℝ) : Prop where
  cut : Cut θ 1
  radii : ∀ n : ℕ, δ n ∈ Ioo (0:ℝ) (1/(n+1:ℝ))
  bound : ∀ n, fits K ρ n (terms θ δ F n)

def Differences (K : Set (E N)) (ρ : Field N) (F : ℕ → Batch ι N) :=
  ∀ n : ℕ, Fast K ρ ((n:ℝ)+3) (F (n+1) - F n)

lemma select (hf : Differences K ρ F) : ∃ θ δ, Choice K ρ F θ δ := by
  obtain ⟨θ,hθ⟩ := cut_exists one_pos
  choose δ hr hb using fun n => select_one hθ (hf n)
  exact ⟨θ,δ,hθ,hr,hb⟩

lemma Choice.shrinks (hc : Choice K ρ F θ δ) : Tendsto δ atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hc.radii n).1.le)
      (fun n => (hc.radii n).2.le)


end Corner.PulseSum
