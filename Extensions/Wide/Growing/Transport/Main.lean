module

public import Wide.Growing.Transport.ScheduledStack
public import Wide.Growing.Transport.ScheduledInverse

/-!
# Packet transport with independent shifts in every channel

The shifts can vary across blocks and coordinates. All channels share the
original denominator, wire alphabet, height bounds and repair budgets.
-/
