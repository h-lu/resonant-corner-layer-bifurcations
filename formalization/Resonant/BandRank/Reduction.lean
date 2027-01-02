module
public import Resonant.BandRank.Gap

@[expose] public noncomputable section
namespace Corner.BandRank
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Module
variable {r k n j m i p : ℕ} {v : Normal} {M : Fin r → Cylinder} {Y : Cylinder}
  {L : Levels} {ψ : Traveling} {h a b c t ε K J T S δ : ℝ} {A : Set ℝ}
  {e : Fin k → Packet r} {u w y z : Packet r} {x : E k} {f g : Wave}
  {P : Packets.System v M h} {l : Fin r} {d : ℤ} {μ : ℂ}
open Centers (admissible)
open PacketSpace (band)
variable {q : Fin r → ℕ}
open Away
open SlowScale (Decides)
variable {ι : Type} {R : Regime ι} {L₀ : Fin r → Levels} {ψ₀ : Fin r → Traveling}

variable {N : ℕ} {D : Set (E N)} {U : Family N} {d₀ : Data N}
  {P₀ : Feet N r} {β : Field N}

def Sufficient (v : Normal) (M : Fin r → Cylinder) :=
  ∀ R : Regime ℝ, R.l.NeBot → Decides R → Required R v M

def Approx (d : Data N) (U : Family N) :=
  ∀ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ u, Solves d h u ∧ SupLE d (u - U h) (h ^ K)

lemma solutions (H : Models v M L₀ ψ₀) (ha : TubeChart.Assembly v d₀ D U P₀ M β)
    (hs : Sufficient v M) : Approx d₀ U := by
  let B : Folds.Base N := ⟨d₀,ha.geometry⟩
  let W : Cluster.Weight B := ⟨β,ha.weight.1,ha.weight.2.1⟩
  obtain ⟨S,G⟩ := StaticRoot.input (β := W) ha
  let R : Regime ℝ := ⟨𝓝[>] 0,id,tendsto_id⟩
  intro K
  apply SlowScale.test (R := R)
  intro l hl
  let R' := SlowScale.refineAt R hl
  have hd : Decides R' := SlowScale.decides hl
  have hn : R'.l.NeBot := l.neBot
  obtain ⟨T,k,E⟩ := minimum H hd
  obtain ⟨d,hg⟩ := hs R' hn hd _ _ (E.deeper (le_of_lt (lt_add_one T)))
  exact StaticRoot.close G (by linarith [E.large] : 0 < T+1+1) (E.valid G.pos)
    (covers R' v M (T+1)) hg K

end Corner.BandRank
